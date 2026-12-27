import Std

/-!
# Orthogonal cube directions in the nonnegative octant (§16)

The scalar laws below are elementary properties of real arithmetic.
They are explicit hypotheses, so the argument applies to any compatible
ordered scalar system using only the Lean standard library.

The three directions of the cube are its columns. At a point of the
cube, each column can be directed along some inward segment. If every
inward direction belongs to the nonnegative octant, the point must be
a vertex and the inward columns are exactly the three positive axes.
Recovering that octant containment from surrounding tiles is separate.
-/

namespace Chair.Orthant

universe u

/-- Only basic scalar identities, monotonicity and absence of zero divisors
are needed. The linear order is supplied separately. -/
structure ScalarLaws (R : Type u) [Zero R] [One R] [LE R] [Add R] [Mul R] [Neg R] : Prop where
  distinct : (0 : R) ≠ 1
  zero_add : ∀ x : R, 0 + x = x
  add_zero : ∀ x : R, x + 0 = x
  mul_zero : ∀ x : R, x * 0 = 0
  mul_one : ∀ x : R, x * 1 = x
  add_mono : ∀ {x y s t : R}, x ≤ y → s ≤ t → x + s ≤ y + t
  mul_mono : ∀ {x y z : R}, 0 ≤ x → y ≤ z → x * y ≤ x * z
  zero_product : ∀ {x y : R}, x * y = 0 → x = 0 ∨ y = 0
  add_neg : ∀ x : R, x + -x = 0
  neg_mul : ∀ x y : R, (-x) * y = -(x * y)
  mul_neg : ∀ x y : R, x * (-y) = -(x * y)
  neg_add : ∀ x y : R, -(x + y) = -x + -y
  neg_neg : ∀ x : R, -(-x) = x

abbrev Ray (R : Type u) := Fin 3 → R

variable {R : Type u} [Zero R] [One R] [LE R] [Add R] [Mul R] [Neg R]

def axis (j : Fin 3) : Ray R := fun k => if k = j then 1 else 0

def dot (x y : Ray R) : R := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

def Nonnegative (x : Ray R) : Prop := ∀ i, 0 ≤ x i

def opposite (x : Ray R) : Ray R := fun i => -(x i)

def Orthonormal (A : Fin 3 → Ray R) : Prop :=
  ∀ i j, dot (A i) (A j) = if i = j then 1 else 0

private theorem support (s : ScalarLaws R) {x : Ray R} (h : dot x x = 1) :
    ∃ i, x i ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  have he (i) : x i = 0 := Classical.byContradiction fun hne => hn ⟨i,hne⟩
  apply s.distinct
  simpa only [dot,he,s.mul_zero,s.add_zero] using h

private theorem dot_opposite_left (s : ScalarLaws R) (x y : Ray R) :
    dot (opposite x) y = -dot x y := by
  simp only [dot,opposite,s.neg_mul,s.neg_add]

private theorem dot_opposite_right (s : ScalarLaws R) (x y : Ray R) :
    dot x (opposite y) = -dot x y := by
  simp only [dot,opposite,s.mul_neg,s.neg_add]

private theorem negative_zero (s : ScalarLaws R) : -(0:R) = 0 :=
  (s.zero_add _).symm.trans (s.add_neg 0)

/-- Reversing any subset of the three columns preserves orthonormality. -/
private theorem flip_orthonormal (s : ScalarLaws R) {A B : Fin 3 → Ray R}
    (orth : Orthonormal A) (flip : ∀ i, B i = A i ∨ B i = opposite (A i)) :
    Orthonormal B := by
  intro i j
  by_cases e : i = j
  · subst j
    rcases flip i with h|h
    · rw [h,orth]
    · rw [h,dot_opposite_left s,dot_opposite_right s,s.neg_neg,orth]
  · rcases flip i with hi|hi <;> rcases flip j with hj|hj <;>
      simp only [hi,hj,dot_opposite_left s,dot_opposite_right s,orth i j,if_neg e,negative_zero s]


private theorem add_nonnegative (s : ScalarLaws R) {x y : R}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  simpa only [s.add_zero] using s.add_mono hx hy

private theorem mul_nonnegative (s : ScalarLaws R) {x y : R}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  simpa only [s.mul_zero] using s.mul_mono hx hy

variable [Std.IsLinearOrder R]

private theorem sum_zero (s : ScalarLaws R) {x y : R}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x + y = 0) : x = 0 ∧ y = 0 := by
  have a := s.add_mono (Std.le_refl x) hy
  have b := s.add_mono hx (Std.le_refl y)
  rw [he,s.add_zero] at a
  rw [he,s.zero_add] at b
  exact ⟨Std.le_antisymm a hx,Std.le_antisymm b hy⟩

private theorem positive_root (s : ScalarLaws R) {x : R}
    (hx : 0 ≤ x) (he : x * x = 1) : x = 1 := by
  rcases Std.le_total (a := x) (b := 1) with h|h
  · have ht := s.mul_mono hx h
    rw [he,s.mul_one] at ht
    exact Std.le_antisymm h ht
  · have ht := s.mul_mono hx h
    rw [he,s.mul_one] at ht
    exact Std.le_antisymm ht h

private theorem disjoint_support (s : ScalarLaws R) {x y : Ray R}
    (hx : Nonnegative x) (hy : Nonnegative y) (he : dot x y = 0) (k : Fin 3) :
    x k = 0 ∨ y k = 0 := by
  have hn (i) := mul_nonnegative s (hx i) (hy i)
  obtain ⟨h01,h2⟩ := sum_zero s (add_nonnegative s (hn 0) (hn 1)) (hn 2) he
  obtain ⟨h0,h1⟩ := sum_zero s (hn 0) (hn 1) h01
  apply s.zero_product
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

private theorem one_entry (s : ScalarLaws R) {v : Ray R} (hn : Nonnegative v)
    (hv : dot v v = 1) (i : Fin 3) (h : ∀ j, j ≠ i → v j = 0) : v = axis i := by
  have sq : v i * v i = 1 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · simpa only [dot,h 1 (by decide),h 2 (by decide),s.mul_zero,s.add_zero] using hv
    · simpa only [dot,h 0 (by decide),h 2 (by decide),s.mul_zero,s.add_zero,s.zero_add] using hv
    · simpa only [dot,h 0 (by decide),h 1 (by decide),s.mul_zero,s.zero_add] using hv
  funext j
  by_cases e : j = i
  · subst j
    exact (positive_root s (hn i) sq).trans (if_pos rfl).symm
  · exact (h j e).trans (if_neg e).symm

private theorem onto {f : Fin 3 → Fin 3} (h : Function.Injective f) :
    Function.Surjective f := by
  intro j
  have h01 : f 0 ≠ f 1 := fun e => (by decide : (0 : Fin 3) ≠ 1) (h e)
  have h02 : f 0 ≠ f 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (h e)
  have h12 : f 1 ≠ f 2 := fun e => (by decide : (1 : Fin 3) ≠ 2) (h e)
  rcases (show f 0 = j ∨ f 1 = j ∨ f 2 = j by omega) with e|e|e
  · exact ⟨0,e⟩
  · exact ⟨1,e⟩
  · exact ⟨2,e⟩

/-- Nonnegative orthonormal columns form a permutation matrix.
Each column has a nonempty support. Orthogonality forces these supports
to be disjoint, so each has exactly one entry, necessarily equal to one. -/
theorem nonnegative_axes (s : ScalarLaws R) {A : Fin 3 → Ray R}
    (orth : Orthonormal A) (hn : ∀ i, Nonnegative (A i)) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ Function.Surjective σ ∧
      ∀ i, A i = axis (σ i) := by
  have len (i) : dot (A i) (A i) = 1 := (orth i i).trans (if_pos rfl)
  let σ (i) := Classical.choose (support s (len i))
  have nz (i) : A i (σ i) ≠ 0 := Classical.choose_spec (support s (len i))
  have off {i j : Fin 3} (h : i ≠ j) : A i (σ j) = 0 :=
    (disjoint_support s (hn i) (hn j) ((orth i j).trans (if_neg h)) (σ j)).resolve_right (nz j)
  have inj : Function.Injective σ := by
    intro i j e
    exact Classical.byContradiction fun h => nz i (e.symm ▸ off h)
  refine ⟨σ,inj,onto inj,fun i => one_entry s (hn i) (len i) _ ?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := onto inj j
  exact off (fun e => hj (congrArg σ e.symm))

/-- For a unit vector the two signs cannot both point into the
nonnegative octant. -/
theorem no_opposite_pair (s : ScalarLaws R) {v : Ray R} (hv : dot v v = 1)
    (hp : Nonnegative v) (hm : Nonnegative (opposite v)) : False := by
  obtain ⟨i,hi⟩ := support s hv
  exact hi (sum_zero s (hp i) (hm i) (s.add_neg (v i))).1

/-- Local cube coordinates p lie between zero and one. The predicate D
records the directions of inward segments at this point. Only the six
possible signs of the three unit edge directions A are required. -/
def CubeRays (p : Ray R) (A : Fin 3 → Ray R) (D : Ray R → Prop) : Prop :=
  ∀ i, 0 ≤ p i ∧ p i ≤ 1 ∧ (p i ≠ 1 → D (A i)) ∧ (p i ≠ 0 → D (opposite (A i)))

/-- If all inward rays lie in the nonnegative octant, the point is a
vertex and its three inward edges are the positive coordinate axes in
some order. The choice of sign is determined by the endpoint. -/
theorem cube_vertex (s : ScalarLaws R) {A : Fin 3 → Ray R} {p : Ray R} {D : Ray R → Prop}
    (orth : Orthonormal A) (rays : CubeRays p A D) (inside : ∀ v, D v → Nonnegative v) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ Function.Surjective σ ∧
      ∀ i, (p i = 0 ∧ A i = axis (σ i)) ∨ (p i = 1 ∧ opposite (A i) = axis (σ i)) := by
  classical
  let B (i : Fin 3) := if p i = 0 then A i else opposite (A i)
  have flip (i) : B i = A i ∨ B i = opposite (A i) := by
    unfold B
    split <;> simp
  have good (i) : Nonnegative (B i) := by
    apply inside
    unfold B
    split
    · next h => exact (rays i).2.2.1 (fun e => s.distinct (h.symm.trans e))
    · next h => exact (rays i).2.2.2 h
  obtain ⟨σ,inj,sur,he⟩ := nonnegative_axes s (flip_orthonormal s orth flip) good
  refine ⟨σ,inj,sur,fun i => ?_⟩
  by_cases e : p i = 0
  · exact .inl ⟨e, (if_pos e).symm.trans (he i)⟩
  · have top : p i = 1 := Classical.byContradiction fun h =>
      no_opposite_pair s ((orth i i).trans (if_pos rfl))
        (inside _ ((rays i).2.2.1 h)) (inside _ ((rays i).2.2.2 e))
    exact .inr ⟨top, (if_neg e).symm.trans (he i)⟩

end Chair.Orthant
