import Chair.SeedSymmetry
import Chair.MarkedBound

/-!
# Proposition 2. Sharp orders of the symmetry groups on the grid (§6)

The order counts all signed grid motions preserving the indicated data,
including motions whose translation part is nonzero. An enumeration must
be exhaustive and contain no repetitions. The bounds for arbitrary
finite lists imply that such enumerations exist. In the explicit seed
the motions about the origin alone attain the bounds.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

/-- Each motion satisfying the predicate occurs exactly once. -/
def Enumerates (P : Pose → Prop) (gs : List Pose) : Prop :=
  gs.Nodup ∧ ∀ g, g ∈ gs ↔ P g

/-- Reordering an enumeration cannot change its count. -/
theorem Enumerates.perm {P : Pose → Prop} {gs hs : List Pose}
    (m : Enumerates P gs) (n : Enumerates P hs) : gs.Perm hs := by
  apply List.perm_iff_count.mpr
  intro g
  simp only [m.1.count,n.1.count,show g ∈ gs ↔ g ∈ hs from (m.2 g).trans (n.2 g).symm]

def ProperMarkedSym (T : Pose → Prop) (g : Pose) : Prop :=
  MarkedSym T g ∧ determinant g.h = 1

def SymmetryLists (T : Pose → Prop) (ms ps bs : List Pose) : Prop :=
  Enumerates (MarkedSym T) ms ∧ Enumerates (ProperMarkedSym T) ps ∧
  Enumerates (BareSym T) bs

private theorem saturated {P : Pose → Prop} {n : Nat}
    (bound : ∀ gs : List Pose, gs.Nodup → (∀ g ∈ gs, P g) → gs.length ≤ n)
    {gs : List Pose} (nd : gs.Nodup) (mem : ∀ g ∈ gs, P g) (size : gs.length = n) :
    Enumerates P gs := by
  refine ⟨nd,fun g => ⟨mem g,fun hg => ?_⟩⟩
  apply Classical.byContradiction
  intro missing
  have all : ∀ x ∈ g :: gs, P x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hg
    · exact mem x hx
  have h := bound _ (List.nodup_cons.mpr ⟨missing,nd⟩) all
  rw [List.length_cons] at h
  omega

private theorem finite_list {P : Pose → Prop} {n : Nat}
    (bound : ∀ gs : List Pose, gs.Nodup → (∀ g ∈ gs, P g) → gs.length ≤ n) :
    ∃ gs, Enumerates P gs := by
  induction n with
  | zero =>
    exact ⟨[],saturated bound (by simp) (by simp) rfl⟩
  | succ n ih =>
    by_cases attains : ∃ gs : List Pose,
        gs.Nodup ∧ (∀ g ∈ gs, P g) ∧ gs.length = n + 1
    · obtain ⟨gs,nd,m,e⟩ := attains
      exact ⟨gs,saturated bound nd m e⟩
    · apply ih
      intro gs nd m
      have h := bound gs nd m
      have ne : gs.length ≠ n + 1 := fun e => attains ⟨gs,nd,m,e⟩
      omega

def properOnly (gs : List Pose) := gs.filter fun g => determinant g.h == 1

private theorem proper_list {T : Pose → Prop} {ms : List Pose}
    (m : Enumerates (MarkedSym T) ms) :
    Enumerates (ProperMarkedSym T) (properOnly ms) := by
  refine ⟨m.1.filter _,fun g => ?_⟩
  rw [properOnly,List.mem_filter,m.2 g,beq_iff_eq]
  rfl

/-- The three orders are defined and bounded for every registered binary
tiling in proper representatives. -/
theorem symmetry_bounds {T : Pose → Prop} (t : GridTiling rotations binaryBetween T) :
    ∃ ms ps bs, SymmetryLists T ms ps bs ∧
      ms.length ≤ 16 ∧ ps.length ≤ 8 ∧ bs.length ≤ 48 := by
  obtain ⟨ms,m⟩ := finite_list (P := MarkedSym T) (n := 16)
    (fun gs nd h => (marked_bound t gs nd h).1)
  obtain ⟨bs,b⟩ := finite_list (bare_bound t)
  have limits := marked_bound t ms m.1 (fun g => (m.2 g).mp)
  exact ⟨ms,properOnly ms,bs,⟨m,proper_list m,b⟩,limits.1,limits.2,
    bare_bound t bs b.1 (fun g => (b.2 g).mp)⟩

def centered (rs : List Vec) : List Pose := rs.map fun r => ⟨r,zero⟩

private theorem centered_list {P : Pose → Prop} {n : Nat}
    (bound : ∀ gs : List Pose, gs.Nodup → (∀ g ∈ gs, P g) → gs.length ≤ n)
    {rs : List Vec} (nd : rs.Nodup) (m : ∀ r ∈ rs, P ⟨r,zero⟩) (size : rs.length = n) :
    Enumerates P (centered rs) := by
  apply saturated bound
  · exact List.pairwise_map.mpr (nd.imp fun ne eq => ne (congrArg Pose.h eq))
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact m r hr
  · rw [centered,List.length_map,size]

/-- At the seed all symmetries fix the origin. The witnesses are the
sixteen frames preserving the third axis, their proper subgroup, and
all forty-eight signed frames after erasing the marks. -/
theorem seed_enumerations :
    SymmetryLists limitTiling (centered seedFrames) (properOnly (centered seedFrames))
      (centered allFrames) ∧
    (centered seedFrames).length = 16 ∧ (properOnly (centered seedFrames)).length = 8 ∧
    (centered allFrames).length = 48 := by
  have h := seed_tiling.1
  have sizes : allFrames.Nodup ∧ allFrames.length = 48 := by decide +kernel
  have m := centered_list (P := MarkedSym limitTiling)
    (fun gs nd hm => (marked_bound h gs nd hm).1) seed_frame_counts.1
    (fun _ => marked_seed_symmetry) seed_frame_counts.2.1
  have b := centered_list (bare_bound h) sizes.1 (fun _ => bare_seed_symmetry) sizes.2
  refine ⟨⟨m,proper_list m,b⟩,?_,?_,?_⟩
  · rw [centered,List.length_map,seed_frame_counts.2.1]
  · rw [properOnly,centered,List.filter_map,List.length_map]
    exact seed_frame_counts.2.2
  · rw [centered,List.length_map,sizes.2]

/-- Proposition 2 for grid motions. One legal infinite tiling attains
all three upper bounds simultaneously. -/
theorem proposition_two :
    (∀ T, GridTiling rotations binaryBetween T →
      ∃ ms ps bs, SymmetryLists T ms ps bs ∧
        ms.length ≤ 16 ∧ ps.length ≤ 8 ∧ bs.length ≤ 48) ∧
    GridTiling rotations binaryBetween limitTiling ∧
    (∃ ms ps bs, SymmetryLists limitTiling ms ps bs ∧
      ms.length = 16 ∧ ps.length = 8 ∧ bs.length = 48) :=
  ⟨fun _ => symmetry_bounds,seed_tiling.1,⟨_,_,_,seed_enumerations⟩⟩

end Chair.Census
