import Chair.ParentGrid
import Chair.Seams
import Chair.Period
import Chair.Erasure
import Chair.Descent

/-!
# Proposition 1. Unique grouping and aperiodicity on the registered grid

Each group has the footprint of the doubled chair, by group_footprint.
Common parity lets us pass to a single coarser grid. Mark transmission
makes the resulting tiling legal, so the argument iterates. In fact a
translation preserving just the set of centers already has to vanish.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {a v : Vec}

/-- No child can belong to two different groups. -/
theorem GridTiling.group_disjoint (t : GridTiling rotations binaryBetween T)
    {c d : Pose} (g : GroupAt T c) (h : GroupAt T d) (ne : c ≠ d)
    {k l : Pose} (hk : k ∈ K) (hl : l ∈ K) :
    composePose c k ≠ composePose d l := by
  intro e
  obtain ⟨_,_,_,unique⟩ := t.unique_group (g.2 k hk)
  exact ne ((unique _ g ⟨k,hk,rfl⟩).trans (unique _ h ⟨l,hl,e.symm⟩).symm)

/-- After choosing a common origin, halve all group centers. The parent
is itself a registered tiling obeying exactly the same binary rule. -/
theorem GridTiling.parent_grid (t : GridTiling rotations binaryBetween T)
    (co : ∀ c, GroupAt T c → SameParity a c.d) :
    GridTiling rotations binaryBetween (Parent T a) := by
  obtain ⟨cover,sep⟩ := parent_occupancy t co
  refine ⟨fun p hp => t.frame (expand a p) hp.1,cover,sep,?_⟩
  intro p hp q hq ne
  have dist : expand a p ≠ expand a q := fun e => ne (expand_inj e)
  apply parent_match (a := a) (p := p) (q := q) (t.frame (expand a p) hp.1 : p.h ∈ rotations)
    (t.frame (expand a q) hq.1 : q.h ∈ rotations)
  intro k hk l hl
  exact t.matchFaces _ (hp.2 k hk) _ (hq.2 l hl) (t.group_disjoint hp hq dist hk hl)

private def coordinates (x : Vec) (i : Fin 3) : Int :=
  if i = 0 then x.x else if i = 1 then x.y else x.z

/-- A period of the center set descends through the hierarchy. -/
theorem GridTiling.no_center_period (t : GridTiling rotations binaryBetween T)
    (per : ∀ x, HasCenter T x ↔ HasCenter T (add x v)) : v = zero := by
  let P (S : Pose → Prop) (z : Chair.Descent.Vec) :=
    GridTiling rotations binaryBetween S ∧ ∃ u, coordinates u = z ∧
      ∀ x, HasCenter S x ↔ HasCenter S (add x u)
  have step : ∀ S z, P S z → ∃ R w, P R w ∧ ∀ i, z i = 2 * w i := by
    rintro S _ ⟨ts,u,rfl,h⟩
    obtain ⟨b,co⟩ := ts.common_parity
    obtain ⟨w,rfl⟩ := ts.halve_period h
    refine ⟨Parent S b,coordinates w,⟨ts.parent_grid co,w,rfl,ts.parent_period b h⟩,?_⟩
    intro i
    simp only [coordinates,twice,add]
    split
    · omega
    · split <;> omega
  have e := Chair.Descent.vanishes_of_descent P step
    (show P T (coordinates v) from ⟨t,v,rfl,per⟩)
  have hx : v.x = 0 := congrFun e 0
  have hy : v.y = 0 := congrFun e 1
  have hz : v.z = 0 := congrFun e 2
  cases v
  simp_all only [zero]

/-- A translation of the unmarked cell partition preserves its centers. -/
theorem GridTiling.no_unmarked_period (t : GridTiling rotations binaryBetween T)
    (h : UnmarkedPeriod T v) : v = zero :=
  t.no_center_period (t.center_of_unmarked h)

/-- This also excludes nonzero shifts stated in doubled cell coordinates. -/
theorem GridTiling.no_doubled_shift (t : GridTiling rotations binaryBetween T)
    (h : ∀ xs : List Vec, (∃ p, T p ∧ (cells p).Perm xs) ↔
      ∃ q, T q ∧ (cells q).Perm (xs.map (add v))) : v = zero := by
  obtain ⟨u,rfl,hu⟩ := t.integral_shift h
  rw [t.no_unmarked_period hu]
  rfl

/-- Proposition 1. No distinguished root or assumed hierarchy is required. -/
theorem proposition_one (t : GridTiling rotations binaryBetween T) :
    Grouping T (GroupAt T) ∧
    (∀ S, Grouping T S → S = GroupAt T) ∧
    (∀ p, T p → ∃ c, GroupAt T c ∧ Child c p ∧ ∀ b, GroupAt T b → Child b p → b = c) ∧
    (∃ a, (∀ c, GroupAt T c → SameParity a c.d) ∧
      GridTiling rotations binaryBetween (Parent T a)) ∧
    (∀ v, UnmarkedPeriod T v → v = zero) := by
  obtain ⟨a,co⟩ := t.common_parity
  exact ⟨t.grouping,fun _ => t.grouping_unique,fun _ => t.unique_group,
    ⟨a,co,t.parent_grid co⟩,fun _ => t.no_unmarked_period⟩

end Chair.Census
