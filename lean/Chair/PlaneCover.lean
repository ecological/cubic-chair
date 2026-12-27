import Chair.PlaneAxis
import Chair.LocalFinite
import Chair.CellSpace
import Chair.BoxCover
import Chair.CubeClosed

/-!
# A rectangular contact at the chosen plane (§16)

Take the finite list of cubes meeting the open unit region. Its
closed members also cover the bottom face, by a short upward move.
Apply the finite box argument to their plane sections extended
vertically. The selected cube contains the corner and has both a
planar patch in the bottom face and an interior point above it.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [LawfulOrderLT R] in
private theorem upward {x : Ray R} (hx : PositiveUnit x) :
    Along (fun t => PositiveUnit (move (ground x) (axis 2) t)) := by
  refine ⟨1,OrderedRing.zero_lt_one,?_⟩
  intro t ht hi i
  by_cases e : i = 2
  · simpa only [move,ground,axis,if_pos e,Semiring.one_mul,show (0:R) + t = t by grind] using
      (show 0 < t ∧ t < 1 from ⟨ht,hi⟩)
  · simpa only [move,ground,axis,if_neg e,Semiring.zero_mul,Semiring.add_zero] using hx i

private theorem still_away {p d : Ray R} (L : List (Cube R))
    (none : ∀ c ∈ L, ¬ c.contains p) :
    Along (fun t => ∀ c ∈ L, ¬ c.contains (move p d t)) := by
  induction L with
  | nil => exact ⟨1,OrderedRing.zero_lt_one,by simp⟩
  | cons c L ih =>
    obtain ⟨hc,hl⟩ := List.forall_mem_cons.mp none
    obtain ⟨l,h,hp,avoid⟩ := cube_closed c p hc
    have small : Along (fun t => Box l h (move p d t)) :=
      along_three (P := fun i t => l i < p i + d i * t ∧ p i + d i * t < h i)
        (fun i => along_interval (hp i).1 (hp i).2 _)
    exact (small.both (ih hl)).weaken
      (fun _ _ e => List.forall_mem_cons.mpr ⟨avoid _ e.1,e.2⟩)

private theorem bottom_covered (L : List (Cube R))
    (cover : ∀ x, PositiveUnit x → ∃ c ∈ L, c.contains x)
    (x : Ray R) (hx : PositiveUnit x) : ∃ c ∈ L, c.contains (ground x) := by
  apply Classical.byContradiction
  intro h
  have none : ∀ c ∈ L, ¬ c.contains (ground x) := fun c hc k => h ⟨c,hc,k⟩
  obtain ⟨_,_,inside,away⟩ := ((upward hx).both (still_away (d := axis 2) L none)).witness
  obtain ⟨c,hc,k⟩ := cover _ inside
  exact away c hc k

/-- Restrict the plane section above by the top of each coordinate
interval. Strict inequalities are recovered by shrinking the box. -/
private def sectionSet (c : Cube R) (x : Ray R) : Prop :=
  c.contains (ground x) ∧ ∀ i, x i ≤ 1

private theorem closed_section (c : Cube R) : Closed (sectionSet c) := by
  intro x hx
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  by_cases hit : c.contains (ground x)
  · have bad : ¬ ∀ i, x i ≤ 1 := fun h => hx ⟨hit,h⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp bad
    let l : Ray R := fun j => if j = i then 1 else x j - 1
    refine ⟨l,fun j => x j + 1,?_,?_⟩
    · intro j
      unfold l
      split <;> grind
    · intro y hy h
      have a : 1 < y i := by simpa only [l,if_pos rfl] using (hy i).1
      exact not_lt_of_ge (h.2 i) a
  · obtain ⟨a,b,hab,avoid⟩ := cube_closed c _ hit
    let l : Ray R := fun j => if j = 2 then x j - 1 else a j
    let h : Ray R := fun j => if j = 2 then x j + 1 else b j
    refine ⟨l,h,?_,?_⟩
    · intro j
      by_cases e : j = 2
      · simp only [l,h,if_pos e]
        grind
      · simpa only [l,h,ground,if_neg e] using hab j
    · intro y hy k
      apply avoid _ _ k.1
      intro j
      by_cases e : j = 2
      · simpa only [ground,if_pos e] using hab j
      · simpa only [l,h,ground,if_neg e] using hy j

private theorem restrict_section {c : Cube R} (hit : InteriorPositive (sectionSet c)) :
    InteriorPositive (fun x => PositiveUnit x ∧ c.contains (ground x)) := by
  obtain ⟨l,u,h,hpos,inside⟩ := hit
  have top := (inside u (fun j => (hpos j).2)).2
  have cuts (i) : ∃ a, 0 ≤ a ∧ l i ≤ a ∧ a < u i := by
    rcases le_total (a := 0) (b := l i) with e|e
    · exact ⟨l i,e,le_refl _,(hpos i).2.1⟩
    · exact ⟨0,le_refl _,e,(hpos i).1⟩
  let a : Ray R := fun i => Classical.choose (cuts i)
  have ha (i) : 0 ≤ a i ∧ l i ≤ a i ∧ a i < u i := Classical.choose_spec (cuts i)
  have mid (i) := field_laws.between _ _ (ha i).2.2
  let m : Ray R := fun i => Classical.choose (mid i)
  have hm (i) : a i < m i ∧ m i < u i := Classical.choose_spec (mid i)
  refine ⟨a,m,u,fun i => ⟨lt_of_le_of_lt (ha i).1 (hm i).1,hm i⟩,?_⟩
  intro y hy
  have sub : Box l h y := fun j =>
    ⟨lt_of_le_of_lt (ha j).2.1 (hy j).1,lt_trans (hy j).2 (hpos j).2.2⟩
  exact ⟨fun j => ⟨lt_of_le_of_lt (ha j).1 (hy j).1,lt_of_lt_of_le (hy j).2 (top j)⟩,
    (inside y sub).1⟩

/-- A cube on the upper side meets the origin, has interior in the
open unit region and contains a relatively open rectangle in its base.
The rectangle need not itself have the origin as a vertex. -/
theorem plane_cover (T : Cube R → Prop) (sep : DisjointCubes T)
    (cover : ∀ x, PositiveUnit x → ∃ c, T c ∧ c.contains x) :
    ∃ c, T c ∧ c.contains origin ∧ (∃ x, PositiveUnit x ∧ c.inside x) ∧
      InteriorPositive (fun x => PositiveUnit x ∧ c.contains (ground x)) := by
  classical
  obtain ⟨L,hL,owners⟩ := local_finite T sep
  let meet (c : Cube R) := ∃ x, PositiveUnit x ∧ c.contains x
  let F := L.filter (fun c => decide (meet c))
  have inF : ∀ x, PositiveUnit x → ∃ c ∈ F, c.contains x := by
    intro x hx
    obtain ⟨c,hc,hit⟩ := cover x hx
    have m : meet c := ⟨x,hx,hit⟩
    exact ⟨c,List.mem_filter.mpr ⟨owners c hc m,decide_eq_true m⟩,hit⟩
  have sections : ∀ x, PositiveUnit x → ∃ c ∈ F, sectionSet c x := by
    intro x hx
    obtain ⟨c,hc,hit⟩ := bottom_covered F inF x hx
    exact ⟨c,hc,hit,fun i => le_of_lt (hx i).2⟩
  obtain ⟨c,hc,h0,openRect⟩ :=
    finite_box_cover sectionSet F (fun d _ => closed_section d) sections
  obtain ⟨inL,k⟩ := List.mem_filter.mp hc
  obtain ⟨x,hx,hit⟩ := (show meet c from of_decide_eq_true k)
  have eq : ground (origin : Ray R) = origin := by funext i; simp [ground,origin]
  have first := h0.1
  rw [eq] at first
  obtain ⟨y,hy,box⟩ := inside_in_box c (l := origin) (h := fun _ => 1) hit hx
  exact ⟨c,hL c inL,first,⟨y,box,hy⟩,restrict_section openRect⟩

end Chair.Spatial
