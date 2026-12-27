import Chair.Orthant

/-!
# From three occupied neighbors to octant containment (§16)

A cone contains an open box around a strictly positive direction.
For a ray pointing outside the octant, take the first positive time
at which a coordinate of the translated box center reaches zero.
Move one coordinate of the starting point down and both others up
within the box. Even if several coordinates vanished simultaneously,
the new ray points strictly into just one face neighbor.

The arithmetic uses a densely ordered scalar system with positive
ratios. The spatial application must supply a cube at the corner,
the interior box in its cone and exclusion of the three neighbors.
-/

namespace Chair.Orthant
open Std

universe u
variable {R : Type u} [Zero R] [One R] [LE R] [LT R] [Add R] [Mul R] [Neg R]
  [IsLinearOrder R] [LawfulOrderLT R]

structure LineLaws (R : Type u) [Zero R] [One R] [LE R] [LT R] [Add R] [Mul R] [Neg R]
    : Prop extends ScalarLaws R where
  between : ∀ a b : R, a < b → ∃ c, a < c ∧ c < b
  translate : ∀ {a b : R}, a < b → ∀ c, a + c < b + c
  negPos : ∀ {b : R}, b < 0 → 0 < -b
  ratio : ∀ a b : R, 0 < a → 0 < b → ∃ t, 0 < t ∧ b * t = a

def InteriorPositive (D : Ray R → Prop) : Prop :=
  ∃ l u h : Ray R, (∀ i, 0 < u i ∧ l i < u i ∧ u i < h i) ∧
    ∀ y : Ray R, (∀ i, l i < y i ∧ y i < h i) → D y

def Cone (D : Ray R → Prop) : Prop :=
  ∀ x v, D x → D v → ∀ t : R, 0 < t → D (fun i => x i + v i * t)

def AvoidsNeighbors (D : Ray R → Prop) : Prop :=
  ∀ y, D y → ∀ i, y i < 0 → (∀ j, j ≠ i → 0 < y j) → False

variable {D : Ray R → Prop} {x v : Ray R}

omit [IsLinearOrder R] [LawfulOrderLT R] in
private theorem crossing (s : LineLaws R) {a b : R} (ha : 0 < a) (hb : b < 0) :
    ∃ t : R, 0 < t ∧ a + b * t = 0 := by
  obtain ⟨t,ht,e⟩ := s.ratio a (-b) ha (s.negPos hb)
  have k := congrArg (fun z : R => -z) e
  simp only [s.neg_mul,s.neg_neg] at k
  exact ⟨t,ht,by rw [k,s.add_neg]⟩

private theorem earlier (s : LineLaws R) {a b t r : R}
    (ha : 0 < a) (ht : 0 < t) (le : t ≤ r) (hr : 0 ≤ a + b * r) :
    0 ≤ a + b * t := by
  by_cases h : b < 0
  · have e := s.mul_mono (le_of_lt (s.negPos h)) le
    have rev : b * r ≤ b * t := by
      apply not_lt.mp
      intro f
      have g := s.translate f (-(b * t))
      have d := s.add_mono (le_refl (b * r)) (show -(b * t) ≤ -(b * r) by
        simpa only [s.neg_mul] using e)
      rw [s.add_neg] at g d
      exact not_lt_of_ge d g
    exact le_trans hr (s.add_mono (le_refl a) rev)
  · have bp := s.mul_mono (not_lt.mp h) (le_of_lt ht)
    rw [s.mul_zero] at bp
    have h' := s.add_mono (le_of_lt ha) bp
    rwa [s.add_zero] at h'

private theorem first_zero (s : LineLaws R) (hx : ∀ j, 0 < x j)
    (bad : ∃ i, v i < 0) (L : List (Fin 3)) :
    ∃ t : R, 0 < t ∧ (∃ i, x i + v i * t = 0) ∧
      ∀ j ∈ L, 0 ≤ x j + v j * t := by
  induction L with
  | nil =>
    obtain ⟨i,hi⟩ := bad
    obtain ⟨t,ht,e⟩ := crossing s (hx i) hi
    exact ⟨t,ht,⟨i,e⟩,by simp⟩
  | cons j L ih =>
    obtain ⟨r,hr,zeroAt,ok⟩ := ih
    by_cases k : 0 ≤ x j + v j * r
    · exact ⟨r,hr,zeroAt,List.forall_mem_cons.mpr ⟨k,ok⟩⟩
    have neg : v j < 0 := by
      apply Classical.byContradiction
      intro hn
      have e := s.mul_mono (not_lt.mp hn) (le_of_lt hr)
      rw [s.mul_zero] at e
      have d := s.add_mono (le_of_lt (hx j)) e
      rw [s.add_zero] at d
      exact k d
    obtain ⟨t,ht,z⟩ := crossing s (hx j) neg
    have lt : t ≤ r := not_lt.mp fun h =>
      k (earlier s (hx j) hr (le_of_lt h) (le_of_eq z.symm))
    exact ⟨t,ht,⟨j,z⟩,List.forall_mem_cons.mpr
      ⟨le_of_eq z.symm,fun a ha => earlier s (hx a) ht lt (ok a ha)⟩⟩

/-- A ray outside the octant would admit a perturbation entering
one of the three occupied open octants. -/
theorem cone_inside (s : LineLaws R) (cone : Cone D) (box : InteriorPositive D)
    (avoid : AvoidsNeighbors D) (hv : D v) : Nonnegative v := by
  intro k
  apply not_lt.mp
  intro hk
  obtain ⟨l,u,h,hu,inside⟩ := box
  obtain ⟨t,ht,⟨i,z⟩,ok⟩ := first_zero s (x := u) (fun j => (hu j).1)
    (v := v) ⟨k,hk⟩ [0,1,2]
  have all : ∀ j : Fin 3, j ∈ [0,1,2] := by decide
  obtain ⟨b,lb,bu⟩ := s.between _ _ (hu i).2.1
  have up (j) := s.between _ _ (hu j).2.2
  let y : Ray R := fun j => if j = i then b else Classical.choose (up j)
  have hy : D y := by
    apply inside
    intro j
    unfold y
    split
    · next e => subst j; exact ⟨lb,lt_trans bu (hu i).2.2⟩
    · have e := Classical.choose_spec (up j)
      exact ⟨lt_trans (hu j).2.1 e.1,e.2⟩
  apply avoid _ (cone _ _ hy hv t ht) i
  · change y i + v i * t < 0
    rw [show y i = b from if_pos rfl, ← z]
    exact s.translate bu _
  · intro j ne
    have e : u j < y j := by
      unfold y
      rw [if_neg ne]
      exact (Classical.choose_spec (up j)).1
    exact lt_of_le_of_lt (ok j (all j)) (s.translate e _)

/-- Under the indicated local cone conditions, the cube begins at a
vertex of the missing cell and its three edges follow the grid axes. -/
theorem corner_axes (s : LineLaws R) {A : Fin 3 → Ray R} {p : Ray R}
    (orth : Orthonormal A) (rays : CubeRays p A D) (cone : Cone D)
    (box : InteriorPositive D) (avoid : AvoidsNeighbors D) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ Function.Surjective σ ∧
      ∀ i, (p i = 0 ∧ A i = axis (σ i)) ∨ (p i = 1 ∧ opposite (A i) = axis (σ i)) :=
  cube_vertex s.toScalarLaws orth rays (fun _ => cone_inside s cone box avoid)

end Chair.Orthant
