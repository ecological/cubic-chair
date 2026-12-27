import Chair.ShortMoves
import Chair.SpaceDefs

/-!
# A cube making planar contact has a vertical axis (§16)

A rectangle of contact with the plane z = 0 contains a point where
some local coordinate is on the boundary of the cube. Varying the
point in both directions on either horizontal axis fixes the row of
that coordinate to be vertical. A witness above the plane determines
the sign.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def ground (x : Ray R) : Ray R := fun i => if i = 2 then 0 else x i

private theorem on_boundary {c : Cube R} {u : Ray R} (hu : PositiveUnit u)
    (hc : c.contains (ground u)) (exclude : ∀ x, Neighbor 2 x → ¬ c.inside x) :
    ∃ i, c.coord (ground u) i = 0 ∨ c.coord (ground u) i = 1 := by
  apply Classical.byContradiction
  intro hn
  have h : c.inside (ground u) := by
    intro i
    exact ⟨lt_of_le_of_ne (hc i).1 (fun e => hn ⟨i,.inl e.symm⟩),
      lt_of_le_of_ne (hc i).2 (fun e => hn ⟨i,.inr e⟩)⟩
  let d : Ray R := opposite (axis 2)
  have stay : Along (fun t => c.inside (move (ground u) d t)) := by
    apply along_three (P := fun i t => 0 < c.coord (move (ground u) d t) i ∧
      c.coord (move (ground u) d t) i < 1)
    intro i
    simp only [coord_move]
    exact along_interval (h i).1 (h i).2 _
  have below : Along (fun t => Neighbor 2 (move (ground u) d t)) := by
    refine ⟨1, OrderedRing.zero_lt_one, ?_⟩
    intro t ht lt
    refine ⟨?_,?_,?_⟩
    · simp only [move,d,opposite,axis,ground]
      grind
    · simp only [move,d,opposite,axis,ground]
      grind
    · intro i hi
      simpa only [move,d,opposite,axis,ground,if_neg hi,Ring.neg_mul,Semiring.zero_mul,
        show -(0:R) = 0 by grind,Semiring.add_zero] using hu i
  obtain ⟨_,_,a,b⟩ := (below.both stay).witness
  exact exclude _ a b

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem dot_horizontal (a : Ray R) {j : Fin 3} (hj : j ≠ 2) :
    dot a (axis j) = a j := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp [dot,axis,Semiring.mul_zero,Semiring.mul_one,Semiring.add_zero,
      show ∀ z : R, 0 + z = z by intros; grind]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem ground_move {u d : Ray R} (hd : d 2 = 0) (t : R) :
    ground (move u d t) = move (ground u) d t := by
  funext i
  simp only [ground,move]
  split
  · next h => rw [h,hd,Semiring.zero_mul,Semiring.add_zero]
  · rfl

private theorem horizontal_zero {c : Cube R} {u l h : Ray R} (hu : Box l h u)
    (rect : ∀ y, Box l h y → c.contains (ground y)) {i : Fin 3}
    (active : c.coord (ground u) i = 0 ∨ c.coord (ground u) i = 1)
    {j : Fin 3} (hj : j ≠ 2) : c.A i j = 0 := by
  let d : Ray R := axis j
  have in_box (v : Ray R) : Along (fun t => Box l h (move u v t)) :=
    along_three (P := fun k t => l k < u k + v k*t ∧ u k + v k*t < h k)
      (fun k => along_interval (hu k).1 (hu k).2 _)
  obtain ⟨t,ht,plus,minus⟩ := ((in_box d).both (in_box (opposite d))).witness
  have a := rect _ plus i
  have b := rect _ minus i
  have hd : d 2 = 0 := if_neg (Ne.symm hj)
  have ho : opposite d 2 = 0 := by unfold opposite; rw [hd]; grind
  have f : dot (c.A i) d = c.A i j := dot_horizontal _ hj
  have g : dot (c.A i) (opposite d) = -(c.A i j) := by
    rw [← f]
    unfold dot opposite
    grind
  rw [ground_move hd,coord_move,f] at a
  rw [ground_move ho,coord_move,g,Ring.neg_mul] at b
  have zero : c.A i j * t = 0 := by grind
  exact (Field.of_mul_eq_zero zero).resolve_right (Preorder.ne_of_gt ht)

/-- The cube on the positive side of a planar patch has a unit edge
parallel to the vertical axis and a face on the plane. -/
theorem plane_axis {c : Cube R}
    (h : InteriorPositive (fun x => PositiveUnit x ∧ c.contains (ground x)))
    (exclude : ∀ x, Neighbor 2 x → ¬ c.inside x)
    (unit : ∃ x, PositiveUnit x ∧ c.inside x) :
    ∃ i, (c.p i = 0 ∧ c.A i = axis 2) ∨ (c.p i = 1 ∧ opposite (c.A i) = axis 2) := by
  obtain ⟨l,u,r,hu,rect⟩ := h
  have core : Box l r u := fun j => (hu j).2
  obtain ⟨i,active⟩ := on_boundary (rect u core).1 (rect u core).2 exclude
  have hor := fun j (hj : j ≠ (2 : Fin 3)) =>
    horizontal_zero core (fun y hy => (rect y hy).2) active hj
  have z0 := hor 0 (by decide)
  have z1 := hor 1 (by decide)
  have sq := c.orth i i
  rw [if_pos rfl,dot,z0,z1] at sq
  have rot : (c.A i 2 - 1) * (c.A i 2 + 1) = 0 := by grind
  have sign : c.A i 2 = 1 ∨ c.A i 2 = -1 := by
    rcases Field.of_mul_eq_zero rot with k|k <;> grind
  have start : c.coord (ground u) i = c.p i := by
    unfold Cube.coord dot
    rw [z0,z1,show ground u 2 = 0 by rfl]
    grind
  rw [start] at active
  obtain ⟨x,hx,inner⟩ := unit
  have pos := (hx 2).1
  have inside := inner i
  unfold Cube.coord dot at inside
  rw [z0,z1] at inside
  refine ⟨i,?_⟩
  rcases active with lo|hi
  · have z2 : c.A i 2 = 1 := by rcases sign with e|e <;> rw [e] at inside <;> grind
    refine .inl ⟨lo,?_⟩
    funext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact z0
    · exact z1
    · exact z2
  · have z2 : c.A i 2 = -1 := by rcases sign with e|e <;> rw [e] at inside <;> grind
    refine .inr ⟨hi,?_⟩
    funext j
    by_cases e : j = 2
    · subst j
      simp only [opposite,z2,axis]
      grind
    · simp only [opposite,hor j e,axis,if_neg e]
      grind

end Chair.Spatial
