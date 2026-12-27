import Chair.CubeMotion
import Chair.Sampling

/-!
# A finite list of cubes meeting the positive open unit cube (§16)

Every row of an orthonormal frame has entries of absolute value at
most one. Moving from a point of a cube to its center therefore moves
each ambient coordinate by at most three. Each such center is within
1/8 in every coordinate of a sample point from a fixed finite list.
At the sample point the cube coordinates differ from 1/2 by less than
3/8. Disjoint interiors force each sample to serve at most one cube.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem unit_factor {a : R} (ha : a * a ≤ 1) : -1 ≤ a ∧ a ≤ 1 := by
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  constructor
  · apply not_lt.mp
    intro low
    have h := OrderedRing.mul_lt_mul_of_neg_right low (lt_trans low (by grind))
    grind
  · apply not_lt.mp
    intro high
    have h := OrderedRing.mul_lt_mul_of_pos_right high (lt_trans one high)
    grind

theorem Cube.entry_bound (c : Cube R) (i j : Fin 3) :
    -1 ≤ c.A i j ∧ c.A i j ≤ 1 := by
  have e : dot (c.A i) (c.A i) = 1 := (c.orth i i).trans (if_pos rfl)
  unfold dot at e
  have sq : ∀ k, 0 ≤ c.A i k * c.A i k := by
    intro k
    have h : 0 ≤ (c.A i k)^2 := OrderedRing.sq_nonneg
    grind
  have h₀ := sq 0
  have h₁ := sq 1
  have h₂ := sq 2
  apply unit_factor
  rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j with rfl|rfl|rfl <;> grind

private theorem unit_product {a b : R} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    -1 ≤ a * b ∧ a * b ≤ 1 := by
  rcases le_total (a := b) (b := 0) with h|h
  · have x := OrderedRing.mul_le_mul_of_nonpos_right ha.1 h
    have y := OrderedRing.mul_le_mul_of_nonpos_right ha.2 h
    grind
  · have x := OrderedRing.mul_le_mul_of_nonneg_right ha.1 h
    have y := OrderedRing.mul_le_mul_of_nonneg_right ha.2 h
    grind

private theorem sample_inside (c : Cube R) (x y : Ray R)
    (hx : ∀ i, 2 * c.coord x i = 1)
    (hy : ∀ i, -1 < 8 * (y i - x i) ∧ 8 * (y i - x i) < 1) : c.inside y := by
  intro i
  have part (j) : -1 ≤ c.A i j * (8 * (y j - x j)) ∧ c.A i j * (8 * (y j - x j)) ≤ 1 :=
    unit_product (c.entry_bound i j) ⟨le_of_lt (hy j).1,le_of_lt (hy j).2⟩
  have a := part 0
  have b := part 1
  have d := part 2
  have mid := hx i
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  unfold Cube.coord dot at mid ⊢
  grind

omit [LE R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem sample_owners (T : Cube R → Prop)
    (sep : ∀ c, T c → ∀ d, T d → c ≠ d → ∀ x, c.inside x → ¬ d.inside x)
    (S : List (Ray R)) :
    ∃ L : List (Cube R), (∀ c ∈ L, T c) ∧ ∀ c, T c → ∀ y ∈ S, c.inside y → c ∈ L := by
  induction S with
  | nil => exact ⟨[],by simp⟩
  | cons x S ih =>
    obtain ⟨L,hL,own⟩ := ih
    by_cases h : ∃ d, T d ∧ d.inside x
    · obtain ⟨d,hd,dx⟩ := h
      refine ⟨d :: L,List.forall_mem_cons.mpr ⟨hd,hL⟩,?_⟩
      intro c hc y hy hcy
      rcases List.mem_cons.mp hy with rfl|k
      · have eq : c = d := Classical.byContradiction fun e => sep c hc d hd e _ hcy dx
        exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (own c hc y k hcy)
    · refine ⟨L,hL,?_⟩
      intro c hc y hy hcy
      rcases List.mem_cons.mp hy with rfl|k
      · exact False.elim (h ⟨c,hc,hcy⟩)
      · exact own c hc y k hcy

private theorem center_bounded (c : Cube R) (x : Ray R) (hx : PositiveUnit x) (hc : c.contains x) :
    ∃ z : Ray R, (∀ j, -4 ≤ z j ∧ z j ≤ 4) ∧ ∀ i, 2 * c.coord z i = 1 := by
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  obtain ⟨half,_,twice⟩ := (field_laws (R := R)).ratio 1 2 one (by grind)
  let w : Ray R := fun i => half - c.coord x i
  have bound (i) : -1 ≤ w i ∧ w i ≤ 1 := by
    have h := hc i
    unfold w
    grind
  refine ⟨move x (c.expand w) 1,?_,?_⟩
  · intro j
    have a := unit_product (c.entry_bound 0 j) (bound 0)
    have b := unit_product (c.entry_bound 1 j) (bound 1)
    have d := unit_product (c.entry_bound 2 j) (bound 2)
    have h := hx j
    simp only [move,Cube.expand,Semiring.mul_one]
    grind
  · intro i
    rw [coord_move,dot_expand,Semiring.mul_one]
    unfold w
    grind

/-- All closed cubes of a disjoint-interior family that meet this
open unit region belong to a finite subfamily. -/
theorem local_finite (T : Cube R → Prop)
    (sep : ∀ c, T c → ∀ d, T d → c ≠ d → ∀ x, c.inside x → ¬ d.inside x) :
    ∃ L : List (Cube R), (∀ c ∈ L, T c) ∧
      ∀ c, T c → (∃ x, PositiveUnit x ∧ c.contains x) → c ∈ L := by
  obtain ⟨S,near⟩ := finite_net3 (R := R)
  obtain ⟨L,hL,owners⟩ := sample_owners T sep S
  refine ⟨L,hL,?_⟩
  rintro c hc ⟨x,hx,hcx⟩
  obtain ⟨z,hz,center⟩ := center_bounded c x hx hcx
  obtain ⟨y,hy,close⟩ := near z hz
  exact owners c hc y hy (sample_inside c z y center close)

end Chair.Spatial
