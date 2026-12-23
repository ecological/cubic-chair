import Std

/-!
# Descent in the chair hierarchy (§5) and the one-color example (§6)

The first two results separate the infinite argument from recognizability.
The hypotheses on `outer`, `period`, and `parent` must still be derived from
the chair geometry. The last results concern actual lattice cells and
prove the periodic example for an undecorated chair directly.
-/

namespace Chair.Descent

/-- Integer lattice vectors, indexed in the order x, y, z. -/
abbrev Vec := Fin 3 → Int

/-- A relation whose witnesses can always be halved has only the zero
vector as a witness. The state can change at each step. This also applies
to differences of persistent exceptional corners in Appendix A. -/
theorem vanishes_of_descent {State : Type _} (P : State → Vec → Prop)
    (step : ∀ s v, P s v → ∃ t w, P t w ∧ ∀ i, v i = 2 * w i)
    {s : State} {v : Vec} (hv : P s v) : v = fun _ => 0 := by
  funext i
  suffices ∀ n : Nat, ∀ t w, P t w → (w i).natAbs ≤ n → w i = 0 from
    this (v i).natAbs s v hv (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro t w _ h
    omega
  | succ n ih =>
    intro t w hw h
    obtain ⟨u, z, hz, hdouble⟩ := step t w hw
    have hi := hdouble i
    have hz0 := ih u z hz (by omega)
    omega

/-- §5. An unmarked period vanishes if it preserves a nonempty set of
outer centers of common parity and every doubled period transfers to the
parent. The states can be taken to be the legal registered tilings. -/
theorem no_period_of_hierarchy {State : Type _}
    (period outer : State → Vec → Prop) (parent : State → State)
    (exists_outer : ∀ s, ∃ x, outer s x)
    (parity : ∀ s x y, outer s x → outer s y → ∀ i, x i % 2 = y i % 2)
    (preserves : ∀ s v, period s v → ∀ x, outer s x → outer s (fun i => x i + v i))
    (transfer : ∀ s w, period s (fun i => 2 * w i) → period (parent s) w)
    {s : State} {v : Vec} (hv : period s v) : v = fun _ => 0 := by
  refine vanishes_of_descent period ?_ hv
  intro t u hu
  obtain ⟨x, hx⟩ := exists_outer t
  have h := parity t x _ hx (preserves t u hu x hx)
  let w : Vec := fun i => u i / 2
  have he : ∀ i, u i = 2 * w i := by
    intro i
    have hi : x i % 2 = (x i + u i) % 2 := h i
    dsimp [w]
    omega
  refine ⟨parent t, w, transfer t w ?_, he⟩
  exact (funext he : u = fun i => 2 * w i) ▸ hu

namespace OneColor

/-- Lower corners of the seven cells in the undecorated reference chair.
The sum bound removes just (1,1,1) from the unit bit triples. -/
def cell (x : Vec) : Prop :=
  0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
  x 0 + x 1 + x 2 ≤ 2

/-- The linear form used in the mod-seven construction. -/
def weight (x : Vec) : Int := x 0 + 2 * x 1 + 4 * x 2

/-- Translation vectors of the one-color example. -/
def anchor (x : Vec) : Prop := weight x % 7 = 0

/-- The translated copy based at `t` covers the lattice cell at `x`. -/
def owns (t x : Vec) : Prop := anchor t ∧ cell (fun i => x i - t i)

private def bits (r : Fin 7) : Vec := fun i => ((r.val : Int) / 2 ^ i.val) % 2

private theorem bits_spec : ∀ r : Fin 7, cell (bits r) ∧ weight (bits r) = (r.val : Int) := by
  unfold cell weight
  decide

private theorem residue_injective {u v : Vec} (hu : cell u) (hv : cell v)
    (h : weight u % 7 = weight v % 7) : u = v := by
  unfold cell at hu hv
  have bu : weight u % 7 = weight u :=
    Int.emod_eq_of_lt (by unfold weight; omega) (by unfold weight; omega)
  have bv : weight v % 7 = weight v :=
    Int.emod_eq_of_lt (by unfold weight; omega) (by unfold weight; omega)
  rw [bu, bv] at h
  unfold weight at h
  have h₂ : u 2 = v 2 := by omega
  have h₁ : u 1 = v 1 := by omega
  funext i
  have hi : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hi i with rfl | rfl | rfl <;> omega

private theorem owns_residue {t x : Vec} (h : owns t x) :
    weight (fun i => x i - t i) % 7 = weight x % 7 := by
  have ht := h.1
  unfold anchor at ht
  have he : weight (fun i => x i - t i) = weight x - weight t := by
    dsimp [weight]
    omega
  rw [he, Int.sub_emod, ht, Int.sub_zero, Int.emod_emod]

/-- §6. Each lattice cell belongs to exactly one translated chair.
This is a discrete tiling statement in lower-corner coordinates. -/
theorem unique_owner (x : Vec) : ∃ t, owns t x ∧ ∀ u, owns u x → u = t := by
  let r : Fin 7 := ⟨(weight x % 7).toNat, by omega⟩
  let t : Vec := fun i => x i - bits r i
  obtain ⟨hb, hw⟩ := bits_spec r
  have hr : (r.val : Int) = weight x % 7 := by
    dsimp [r]
    omega
  have ht : owns t x := by
    constructor
    · have he : weight t = weight x - weight (bits r) := by
        dsimp [t, weight]
        omega
      unfold anchor
      omega
    · have he : (fun i => x i - t i) = bits r := by
        funext i
        dsimp [t]
        omega
      rw [he]
      exact hb
  refine ⟨t, ht, ?_⟩
  intro u hu
  have he := residue_injective hu.2 ht.2 ((owns_residue hu).trans (owns_residue ht).symm)
  funext i
  have hi : x i - u i = x i - t i := congrFun he i
  omega

/-- The translation (7,0,0) preserves the entire cell ownership relation. -/
theorem nonzero_period : ∃ v : Vec, v ≠ (fun _ => 0) ∧
    ∀ t x : Vec, owns (fun i => t i + v i) (fun i => x i + v i) ↔ owns t x := by
  let v : Vec := fun i => if i = 0 then 7 else 0
  refine ⟨v, ?_, ?_⟩
  · intro h
    have he : (7 : Int) = 0 := congrFun h 0
    omega
  · intro t x
    have ha : anchor (fun i => t i + v i) ↔ anchor t := by
      simp [anchor, weight, v]
      omega
    have he : (fun i => x i + v i - (t i + v i)) = (fun i => x i - t i) := by
      funext i
      omega
    unfold owns
    rw [ha, he]

end OneColor
end Chair.Descent
