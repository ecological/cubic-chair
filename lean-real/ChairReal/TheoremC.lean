import ChairReal.Marked
import ChairReal.EuclideanHierarchy

/-!
# The two-color cubic chair in Euclidean three-space

The input is EuclideanTiling. No grid, grouping or directional data are
included. The public conclusion uses actual isometries and closed sets.
The dissection in Supertiles.Step is the eight-child template K of the paper.
-/

noncomputable section
namespace Chair.Spatial.RealSpace
open Chair.Dissection Chair.Census Chair.Panels Set

/-- In coordinates of a single member of the family, each relative map acts
by a signed permutation and an integer translation, on every point. -/
def CommonGrid (F : Family) : Prop :=
  ∃ c ∈ F, ∀ f ∈ F, ∃ p : Pose, p.h ∈ allFrames ∧ ∀ x : E3, f x = c (world p x)

theorem common_grid (F : Family) (h : EuclideanTiling F) : CommonGrid F := by
  obtain ⟨s, hs, chart, _⟩ := (registration F h).1
  refine ⟨placement s, hs, ?_⟩
  intro f hf
  obtain ⟨a,rfl⟩ := placement_bijective.2 f
  obtain ⟨p,hp⟩ := chart.1 _ ⟨a,hf,rfl⟩
  refine ⟨p,hp.1,fun x => ?_⟩
  rw [world_eq hp, placement_toSeed, IsometryEquiv.trans_apply,
    IsometryEquiv.apply_symm_apply]

def markedGroup (F : Family) : Set (E3 ≃ᵢ E3) := {e | PreservesMarks F e}
def properMarkedGroup (F : Family) : Set (E3 ≃ᵢ E3) := {e | PreservesMarks F e ∧ Proper e}
def erasedGroup (F : Family) : Set (E3 ≃ᵢ E3) := {e | Set.image e '' solids F = solids F}

/-- Explicit finiteness matters because the natural cardinal of an infinite
set would otherwise evaluate to zero. -/
def Orders (F : Family) (m p u : ℕ) : Prop :=
  (markedGroup F).Finite ∧ (markedGroup F).ncard = m ∧
  (properMarkedGroup F).Finite ∧ (properMarkedGroup F).ncard = p ∧
  (erasedGroup F).Finite ∧ (erasedGroup F).ncard = u

private theorem count {S : Set (E3 ≃ᵢ E3)} {L : List (E3 ≃ᵢ E3)}
    (nd : L.Nodup) (all : ∀ e, e ∈ L ↔ e ∈ S) :
    S.Finite ∧ S.ncard = L.length := by
  classical
  have eq : S = (L.toFinset : Set (E3 ≃ᵢ E3)) := by
    ext e
    rw [Finset.mem_coe, List.mem_toFinset, all]
  rw [eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]
  exact ⟨Finset.finite_toSet _, rfl⟩

theorem symmetry_orders (F : Family) (h : EuclideanTiling F) :
    ∃ m p u, Orders F m p u ∧ m ≤ 16 ∧ p ≤ 8 ∧ u ≤ 48 := by
  obtain ⟨⟨ms,mn,ma,mb⟩,⟨ps,pn,pa,pb⟩⟩ := marked_symmetries F h
  obtain ⟨us,un,ua,ub⟩ := solid_symmetries F h
  obtain ⟨mf,mc⟩ := count (S := markedGroup F) mn ma
  obtain ⟨pf,pc⟩ := count (S := properMarkedGroup F) pn pa
  obtain ⟨uf,uc⟩ := count (S := erasedGroup F) un ua
  exact ⟨_,_,_,⟨mf,mc,pf,pc,uf,uc⟩,mb,pb,ub⟩

theorem sharp_orders : Orders seed 16 8 48 := by
  obtain ⟨⟨ms,mn,ma,mb⟩,⟨ps,pn,pa,pb⟩⟩ := seed_marked_symmetries
  obtain ⟨us,un,ua,ub⟩ := seed_symmetries
  obtain ⟨mf,mc⟩ := count (S := markedGroup seed) mn ma
  obtain ⟨pf,pc⟩ := count (S := properMarkedGroup seed) pn pa
  obtain ⟨uf,uc⟩ := count (S := erasedGroup seed) un ua
  exact ⟨mf,mc.trans mb,pf,pc.trans pb,uf,uc.trans ub⟩

/-- Theorem C, with the proper marked count and the center statement included. -/
theorem theoremC :
    EuclideanTiling seed ∧ Orders seed 16 8 48 ∧
    ∀ F : Family, EuclideanTiling F →
      CommonGrid F ∧
      (∃! U : ℕ → Set (Set E3), U 0 = solids F ∧ Supertiles.Hierarchy U) ∧
      (∀ v : E3, Set.image (fun x => x + v) '' solids F = solids F → v = 0) ∧
      (∀ v : E3, (fun x => x + v) '' boxCenters F = boxCenters F → v = 0) ∧
      (∃ m p u, Orders F m p u ∧ m ≤ 16 ∧ p ≤ 8 ∧ u ≤ 48) := by
  refine ⟨seed_exists, sharp_orders, fun F h => ?_⟩
  obtain ⟨_, centers_free, solids_free⟩ := registration F h
  exact ⟨common_grid F h, euclidean_hierarchy F h, solids_free, centers_free,
    symmetry_orders F h⟩

end Chair.Spatial.RealSpace
