import Chair.SeedMotion
import Chair.SeedLimit
import Chair.SeedChecks
import Chair.PropositionOne

/-!
# Existence and aperiodicity for the registered binary rule

The nested seed constructs one infinite tiling for both rules. The finite
table of 30 poses is used as an invariant. This proof only needs closure
and legality of its entries, not a minimality or realization assertion.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def OrdinaryPair (p q : Pose) : Prop :=
  (∀ x ∈ cells p, x ∉ cells q) ∧
  (adjacent p q = true → relative p q ∈ ordinary)

private theorem substituted_pair {p q k l : Pose} (hp : p.h ∈ rotations)
    (hq : q.h ∈ rotations) (hk : k ∈ K) (hl : l ∈ K)
    (parents : p ≠ q → OrdinaryPair p q) (hne : inflate p k ≠ inflate q l) :
    OrdinaryPair (inflate p k) (inflate q l) := by
  have hf : (expand zero p).h ∈ rotations := hp
  have fk := (mem_rotations_iff k.h).mpr (proper_frames k hk).2
  by_cases e : p = q
  · subst q
    have ne : k ≠ l := fun e => hne (congrArg (inflate p) e)
    refine ⟨inflate_siblings hp hk hl ne,fun h => ?_⟩
    rw [inflate,inflate,relative_move hf fk]
    exact sibling_closed k hk l hl ne (adjacent_unmove hf h)
  · obtain ⟨hd,hr⟩ := parents e
    obtain ⟨sep,proj⟩ := inflate_pair hp hq hd hk hl
    refine ⟨sep,fun h => ?_⟩
    have ho := hr (proj h)
    rw [← inflate_relative hp q l] at h ⊢
    change relative (composePose (expand zero p) k) _ ∈ ordinary
    rw [relative_move hf fk]
    exact seam_closed _ ho k hk l hl (adjacent_unmove hf h)

/-- Every level consists of mutually disjoint poses with only ordinary
face contacts. This is an induction over all levels. -/
theorem level_legal (i : Nat) :
    ∀ p ∈ level i, ∀ q ∈ level i, p ≠ q → OrdinaryPair p q := by
  induction i with
  | zero =>
    intro p hp q hq ne
    obtain ⟨hd,hr⟩ := seed_facts.2 p hp q hq ne
    refine ⟨?_,hr⟩
    simpa [disjoint] using hd
  | succ i ih =>
    intro p hp q hq ne
    rw [level] at hp hq
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    exact substituted_pair (level_frame i a ha) (level_frame i b hb) hk hl (ih a ha b hb) ne

theorem limit_pair {p q : Pose} (hp : limitTiling p) (hq : limitTiling q) (ne : p ≠ q) :
    OrdinaryPair p q := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  exact level_legal (max i j) p (level_mono (Nat.le_max_left i j) hi)
    q (level_mono (Nat.le_max_right i j) hj) ne

theorem limit_frame {p : Pose} (hp : limitTiling p) : p.h ∈ rotations := by
  obtain ⟨i,hi⟩ := hp
  exact level_frame i p hi

/-- The increasing union covers every site and satisfies both rules. -/
theorem seed_tiling :
    GridTiling rotations binaryBetween limitTiling ∧
    GridTiling allFrames fullBetween limitTiling := by
  have sep := fun p (hp : limitTiling p) q (hq : limitTiling q) (ne : p ≠ q) =>
    (limit_pair hp hq ne).1
  have legal := fun p (hp : limitTiling p) q (hq : limitTiling q) (ne : p ≠ q) =>
    ordinary_matches (limit_frame hp) (limit_pair hp hq ne).2
  exact ⟨⟨fun _ => limit_frame,limit_cover,sep,fun p hp q hq ne => (legal p hp q hq ne).2⟩,
    ⟨fun p hp => (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp (limit_frame hp))),
      limit_cover,sep,fun p hp q hq ne => (legal p hp q hq ne).1⟩⟩

/-- Existence and universal aperiodicity on the registered grid. Erasure
allows all frame changes preserving each whole seven-cell tile. -/
theorem registered_binary_aperiodic :
    (∃ T, GridTiling rotations binaryBetween T) ∧
    (∀ T, GridTiling rotations binaryBetween T → ∀ v, UnmarkedPeriod T v → v = zero) :=
  ⟨⟨limitTiling,seed_tiling.1⟩,fun _ t _ h => t.no_unmarked_period h⟩

end Chair.Census
