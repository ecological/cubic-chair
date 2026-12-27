import Chair.ShortMoves

/-!
# Inward directions at a point of a spatial cube

Each active face inequality gives one weak sign constraint. The resulting
cone gives directions in which the initial part of the
ray lies in the closed cube. Directions along a face are included.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def Inward (c : Cube R) (d : Ray R) : Prop :=
  ∀ i, (c.p i = 0 → 0 ≤ dot (c.A i) d) ∧ (c.p i = 1 → dot (c.A i) d ≤ 0)

theorem contains_inward {c : Cube R} {x : Ray R} (h : c.contains x) : Inward c x := by
  intro i
  have a := h i
  unfold Cube.coord at a
  grind

theorem inward_cone (c : Cube R) : Cone (Inward c) := by
  intro x v hx hv t ht i
  change (c.p i = 0 → 0 ≤ dot _ (move x v t)) ∧ (c.p i = 1 → dot _ (move x v t) ≤ 0)
  rw [dot_move]
  constructor
  · intro he
    have a := (hx i).1 he
    have b := OrderedRing.mul_nonneg ((hv i).1 he) (le_of_lt ht)
    grind
  · intro he
    have a := (hx i).2 he
    have b := OrderedRing.mul_nonpos_of_nonpos_of_nonneg ((hv i).2 he) (le_of_lt ht)
    grind

private theorem short_unit {a d : R} (ha : 0 ≤ a ∧ a ≤ 1)
    (hd : (a = 0 → 0 ≤ d) ∧ (a = 1 → d ≤ 0)) :
    Along (fun t => 0 ≤ a + d*t ∧ a + d*t ≤ 1) := by
  have low : Along (fun t => 0 ≤ a + d*t) := by
    by_cases e : a = 0
    · refine ⟨1,OrderedRing.zero_lt_one,?_⟩
      intro t ht _
      have u := OrderedRing.mul_nonneg (hd.1 e) (le_of_lt ht)
      grind
    · have u : Along (fun t => 0 + (-d)*t < a) :=
        small_linear _ _ _ (lt_of_le_of_ne ha.1 (Ne.symm e))
      apply u.weaken
      intro t _ f
      rw [Ring.neg_mul] at f
      grind
  have high : Along (fun t => a + d*t ≤ 1) := by
    by_cases e : a = 1
    · refine ⟨1,OrderedRing.zero_lt_one,?_⟩
      intro t ht _
      have u := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (hd.2 e) (le_of_lt ht)
      grind
    · have u : Along (fun t => a + d*t < 1) := small_linear _ _ _ (lt_of_le_of_ne ha.2 e)
      exact u.weaken (fun _ _ h => le_of_lt h)
  exact low.both high

theorem inward_segment {c : Cube R} (hc : c.contains origin)
    {d : Ray R} (hd : Inward c d) : Along (fun t => c.contains (move origin d t)) := by
  apply along_three (P := fun i t =>
    0 ≤ c.coord (move origin d t) i ∧ c.coord (move origin d t) i ≤ 1)
  intro i
  have h := hc i
  simp only [coord_move,coord_origin] at h ⊢
  exact short_unit h (hd i)

theorem inward_rays {c : Cube R} (hc : c.contains origin) :
    CubeRays c.p c.A (Inward c) := by
  intro i
  have h := hc i
  rw [coord_origin] at h
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  refine ⟨h.1,h.2,?_,?_⟩
  · intro hn j
    rw [c.orth]
    split <;> grind
  · intro hn j
    have e : dot (c.A j) (opposite (c.A i)) = -dot (c.A j) (c.A i) := by
      simp only [dot,opposite,Ring.mul_neg]
      grind
    rw [e,c.orth]
    split <;> grind

end Chair.Spatial
