import Chair.CubeMotion

/-!
# Short segments in boxes and oriented cubes

A point on a cube boundary moves into the interior along the segment
towards the center. At the same time it stays in any given open box
containing it, provided the step is short enough.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def Along (P : R → Prop) : Prop :=
  ∃ ε : R, 0 < ε ∧ ∀ t, 0 < t → t < ε → P t

omit [LE R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem Along.weaken {P Q : R → Prop} (h : Along P) (f : ∀ t, 0 < t → P t → Q t) :
    Along Q := by
  obtain ⟨e,he,a⟩ := h
  exact ⟨e,he,fun t ht lt => f t ht (a t ht lt)⟩

omit [OrderedRing R] in
theorem Along.both {P Q : R → Prop} (h : Along P) (k : Along Q) :
    Along (fun t => P t ∧ Q t) := by
  obtain ⟨e,he,a⟩ := h
  obtain ⟨f,hf,b⟩ := k
  rcases le_total (a := e) (b := f) with l|l
  · exact ⟨e,he,fun t ht lt => ⟨a t ht lt,b t ht (lt_of_lt_of_le lt l)⟩⟩
  · exact ⟨f,hf,fun t ht lt => ⟨a t ht (lt_of_lt_of_le lt l),b t ht lt⟩⟩

theorem Along.witness {P : R → Prop} (h : Along P) : ∃ t, 0 < t ∧ P t := by
  obtain ⟨e,he,a⟩ := h
  obtain ⟨t,ht,lt⟩ := field_laws.between 0 e he
  exact ⟨t,ht,a t ht lt⟩

omit [OrderedRing R] in
theorem along_three {P : Fin 3 → R → Prop} (h : ∀ i, Along (P i)) :
    Along (fun t => ∀ i, P i t) := by
  apply ((h 0).both ((h 1).both (h 2))).weaken
  intro t _ a i
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl
  · exact a.1
  · exact a.2.1
  · exact a.2.2

theorem along_interval {l a h : R} (lo : l < a) (hi : a < h) (b : R) :
    Along (fun t => l < a + b*t ∧ a + b*t < h) := by
  have u : Along (fun t => a + b*t < h) := small_linear _ _ b hi
  have v : Along (fun t => l + (-b)*t < a) := small_linear _ _ (-b) lo
  apply (v.both u).weaken
  intro t _ e
  exact ⟨by have w := e.1; rw [Ring.neg_mul] at w; grind, e.2⟩

theorem move_to_inside (c : Cube R) {x : Ray R} (h : c.contains x) :
    ∃ d, Along (fun t => c.inside (move x d t)) := by
  obtain ⟨m,hm,h1⟩ := (field_laws (R := R)).between 0 1 OrderedRing.zero_lt_one
  let w : Ray R := fun i => m - c.coord x i
  refine ⟨c.expand w,1,OrderedRing.zero_lt_one,?_⟩
  intro t ht lt i
  rw [coord_move,dot_expand]
  have a := OrderedRing.mul_pos hm ht
  have b := OrderedRing.mul_lt_mul_of_pos_right h1 ht
  have f : 0 < 1 - t := by grind
  have g := OrderedRing.mul_le_mul_of_nonneg_right (h i).1 (le_of_lt f)
  have k := OrderedRing.mul_le_mul_of_nonneg_right (h i).2 (le_of_lt f)
  rw [Semiring.one_mul] at b k
  rw [Semiring.zero_mul] at g
  have eq : c.coord x i + w i * t = c.coord x i * (1-t) + m*t := by unfold w; grind
  rw [eq]
  grind

theorem inside_in_box (c : Cube R) {l h x : Ray R} (hc : c.contains x) (hb : Box l h x) :
    ∃ y, c.inside y ∧ Box l h y := by
  obtain ⟨d,hd⟩ := move_to_inside c hc
  have box : Along (fun t => Box l h (move x d t)) :=
    along_three (P := fun i t => l i < x i + d i*t ∧ x i + d i*t < h i)
      (fun i => along_interval (hb i).1 (hb i).2 _)
  obtain ⟨_,_,e⟩ := (hd.both box).witness
  exact ⟨_,e⟩

end Chair.Spatial
