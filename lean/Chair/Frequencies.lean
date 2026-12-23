import Std

/-!
# Exact descendant counts in Appendix C

The input is the displayed child table restricted to its seventeen
allowed shell names. In particular, the geometric argument excluding H
is outside this file. We expand the table into an actual list of descendants
and prove the count of each name at every depth n ≥ 2. The proof proceeds
by induction on depth, with no upper bound on n.

These are counts inside a substitution tree. Relating the table to actual
face neighbors, identifying the exceptional junctions and passing to growing
Euclidean cubes require additional geometric proofs.
-/

namespace Chair.Frequencies

/-- The names A 0 through A 5 encode A₁ through A₆ in the paper, and
likewise for B. The two distinguished names A₀ and B₀ are separate. -/
inductive Shell where
  | Z | A₀ | B₀ | A (i : Fin 6) | B (i : Fin 6) | X | Y
  deriving DecidableEq, Repr

open Shell

/-- Children in positions 0 through 7, as in the displayed table. -/
def children : Shell → List Shell
  | Z => [B₀, B 0, B 1, B 2, B 3, B 4, B 5, Z]
  | A₀ | A _ => [A₀, A 0, A 1, A 2, A 3, A 4, A 5, Z]
  | B₀ | B _ => [B₀, A 0, A 1, A 2, A 3, A 4, A 5, Z]
  | X => [X, A 0, A 1, A 2, A 3, A 4, A 5, Z]
  | Y => [Y, A 0, A 1, A 2, A 3, A 4, A 5, Z]

def descendants : Nat → Shell → List Shell
  | 0, s => [s]
  | n + 1, s => (children s).flatMap (descendants n)

/-- Counts come from the list, and are cast to integers for subtraction. -/
def N (n : Nat) (s t : Shell) : Int := (descendants n s).count t

def delta : Shell → Int
  | Z => 6
  | B₀ | B _ => 0
  | _ => -1

def eX : Shell → Int | X => 1 | _ => 0
def eY : Shell → Int | Y => 1 | _ => 0

/-- Right-hand sides of the seven cases in Appendix C. -/
def formula (b : Int) (s : Shell) : Shell → Int
  | Z => 8 * b
  | A₀ => 6 * b - delta s - eX s - eY s
  | B₀ => 2 * b + delta s
  | A _ => 7 * b
  | B _ => b
  | X => eX s
  | Y => eY s

private theorem step (n : Nat) (s t : Shell) :
    N (n+1) s t = ((children s).map fun u => N n u t).sum := by
  unfold N
  rw [descendants, List.count_flatMap]
  cases s <;> simp [children, Function.comp_def]

set_option maxHeartbeats 2000000 in
private theorem base (s t : Shell) : N 2 s t = formula 1 s t := by
  cases s <;> cases t <;> decide +revert +kernel

set_option maxHeartbeats 2000000 in
private theorem formula_step (s t : Shell) (b : Int) :
    ((children s).map fun u => formula b u t).sum = formula (b*8) s t := by
  cases s <;> cases t <;>
    simp [children, formula, delta, eX, eY] <;> omega

private theorem exact_from_two (k : Nat) (s t : Shell) :
    N (k+2) s t = formula (8^k) s t := by
  induction k generalizing s with
  | zero => exact base s t
  | succ k ih =>
    rw [show k.succ + 2 = (k+2)+1 by omega, step, Int.pow_succ]
    simp only [ih]
    exact formula_step s t _

/-- Counts of each of the seventeen individual names, for any root name. -/
theorem exact_counts (n : Nat) (hn : 2 ≤ n) (s t : Shell) :
    N n s t = formula (8^(n-2)) s t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using exact_from_two k s t

/-- Every descendant list has the expected number of entries. -/
theorem total_descendants (n : Nat) (s : Shell) :
    (descendants n s).length = 8^n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [descendants, List.length_flatMap, Nat.pow_succ]
    cases s <;> simp [children, ih] <;> omega

/-- Numerators of the proposed frequencies with common denominator 64. -/
def weight : Shell → Int
  | Z => 8
  | A₀ => 6
  | B₀ => 2
  | A _ => 7
  | B _ => 1
  | X | Y => 0

/-- The reference count is (weight t / 64) · 8ⁿ, written integrally
as weight t · 8^(n−2). The discrepancy is at most six at every depth n ≥ 2. -/
theorem count_error (n : Nat) (hn : 2 ≤ n) (s t : Shell) :
    let err := N n s t - weight t * 8^(n-2)
    (-6) ≤ err ∧ err ≤ 6 := by
  dsimp only
  rw [exact_counts n hn]
  have bounds : -1 ≤ delta s ∧ delta s ≤ 6 ∧
      -1 ≤ delta s + eX s + eY s ∧ delta s + eX s + eY s ≤ 6 ∧
      0 ≤ eX s ∧ eX s ≤ 1 ∧ 0 ≤ eY s ∧ eY s ≤ 1 := by
    cases s <;> decide +revert +kernel
  cases t <;> simp [formula, weight] <;> omega

/-- Every ordinary name occurs among the descendants of each root at
every depth at least three. -/
theorem ordinary_positive (n : Nat) (hn : 3 ≤ n) (s t : Shell)
    (hx : t ≠ X) (hy : t ≠ Y) : 0 < N n s t := by
  have lower := (count_error n (by omega) s t).1
  have large : (8 : Int) ^ (n-2) ≥ 8 := by
    rw [show n - 2 = (n - 3).succ by omega, Int.pow_succ]
    have pos : (0 : Int) < 8 ^ (n-3) := Int.pow_pos (by decide)
    omega
  cases t <;> simp [weight] at lower hx hy <;> omega

end Chair.Frequencies
