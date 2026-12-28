import Chair.Offsets
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Thirteen projections and the minimum number of offsets

Proposition 4 concerns a set of q offsets modulo q. We index the set by
`Fin q`, with arbitrary integer representatives for each offset. The
injections already imply that these representatives are distinct modulo q.
The proof also derives coprimality with 6 for noncyclic sets.
-/

namespace Chair.Offsets
open Chair.Dissection Chair.Rotations

/-- Exactly the thirteen tests of §11, with all projections taken modulo q. -/
def Projects {q : ℕ} (d : Fin q → Vec) : Prop :=
  ∀ w ∈ axes, Function.Injective (fun i => (dot w (d i) : ZMod q))

/-- Offsets 0, a, …, (q−1)a, with integer coordinate lifts. -/
def progression (q : ℕ) (a : Vec) (i : Fin q) : Vec :=
  ⟨i.val * a.x, i.val * a.y, i.val * a.z⟩

private def corner : Fin 8 → Vec
  | 0 => ⟨0,0,0⟩
  | 1 => ⟨0,0,1⟩
  | 2 => ⟨0,1,0⟩
  | 3 => ⟨0,1,1⟩
  | 4 => ⟨1,0,0⟩
  | 5 => ⟨1,0,1⟩
  | 6 => ⟨1,1,0⟩
  | 7 => ⟨1,1,1⟩

private theorem corner_axes : ∀ i j : Fin 8, i ≠ j →
    sub (corner i) (corner j) ∈ axes ∨ sub (corner j) (corner i) ∈ axes := by
  decide +kernel

private theorem dot_sub_left (a b x : Vec) : dot (sub a b) x = dot a x - dot b x := by
  simp only [dot, sub]
  ring

private theorem dot_sub_right (a x y : Vec) : dot a (sub x y) = dot a x - dot a y := by
  simp only [dot, sub]
  ring

/-- Nonvanishing of all thirteen projections distinguishes the eight subset sums. -/
private theorem eight {q : ℕ} (hq : 0 < q) (x : Vec)
    (h : ∀ w ∈ axes, ¬ (q : ℤ) ∣ dot w x) : 8 ≤ q := by
  letI : NeZero q := ⟨hq.ne'⟩
  let f := fun i => (dot (corner i) x : ZMod q)
  have hf : Function.Injective f := by
    intro i j e
    by_contra ne
    rcases corner_axes i j ne with a | a
    · apply h _ a
      rw [dot_sub_left]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e.symm
    · apply h _ a
      rw [dot_sub_left]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  simpa only [Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective f hf

private theorem eight_offsets {q : ℕ} (hq : 1 < q) {d : Fin q → Vec} (h : Projects d) :
    8 ≤ q := by
  let i : Fin q := ⟨0, by omega⟩
  let j : Fin q := ⟨1, hq⟩
  apply eight (by omega) (sub (d j) (d i))
  intro w hw hd
  rw [dot_sub_right] at hd
  exact (show i ≠ j by simp [i, j]) (h w hw ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hd))

private theorem bijective {q : ℕ} [NeZero q] {f : Fin q → ZMod q}
    (hf : Function.Injective f) : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_fin, ZMod.card]⟩

private theorem permutation_sum {q : ℕ} [NeZero q] {f : Fin q → ZMod q}
    (hf : Function.Injective f) (g : ZMod q → ZMod q) :
    ∑ i, g (f i) = ∑ x, g x :=
  Fintype.sum_bijective f (bijective hf) _ _ fun _ => rfl

private theorem standard {q : ℕ} : Function.Injective (fun i : Fin q => (i.val : ZMod q)) := by
  intro i j eq
  have val := congrArg ZMod.val eq
  dsimp only at val
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at val
  exact Fin.ext val

/-- Summing the permutations x, y, x+y, x−y and their squares. -/
private theorem moments {q : ℕ} [NeZero q] {d : Fin q → Vec} (h : Projects d) :
    (∑ i : Fin q, (i.val : ZMod q)) = 0 ∧
    2 * (∑ i : Fin q, (i.val : ZMod q)^2) = 0 := by
  let X := fun i => ((d i).x : ZMod q)
  let Y := fun i => ((d i).y : ZMod q)
  have hx : Function.Injective X := by
    simpa [dot, X] using h ⟨1,0,0⟩ (by decide)
  have hy : Function.Injective Y := by
    simpa [dot, Y] using h ⟨0,1,0⟩ (by decide)
  have hp : Function.Injective (fun i => X i + Y i) := by
    simpa [dot, X, Y] using h ⟨1,1,0⟩ (by decide)
  have hm : Function.Injective (fun i => X i - Y i) := by
    simpa [dot, X, Y, sub_eq_add_neg] using h ⟨1,-1,0⟩ (by decide)
  have a := permutation_sum hp (fun x => x)
  rw [Finset.sum_add_distrib, permutation_sum hx (fun x => x),
    permutation_sum hy (fun x => x)] at a
  have b : (∑ i, (X i + Y i)^2) + (∑ i, (X i - Y i)^2) =
      2 * (∑ i, (X i)^2) + 2 * (∑ i, (Y i)^2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [permutation_sum hp (fun x => x^2), permutation_sum hm (fun x => x^2),
    permutation_sum hx (fun x => x^2), permutation_sum hy (fun x => x^2), ← two_mul] at b
  rw [permutation_sum standard (fun x => x), permutation_sum standard (fun x => x^2)]
  exact ⟨add_left_cancel (a.trans (add_zero _).symm),
    add_left_cancel (b.symm.trans (add_zero _).symm)⟩

private theorem formulas (q : ℕ) :
    2 * (∑ i ∈ Finset.range q, (i : ℤ)) = (q : ℤ) * (q - 1) ∧
    6 * (∑ i ∈ Finset.range q, (i : ℤ)^2) = (q : ℤ) * (q - 1) * (2*q - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add (6 : ℤ),
      ih.1, ih.2, Nat.cast_succ]
    constructor <;> ring

private theorem divides_moments {q : ℕ} [NeZero q] {d : Fin q → Vec} (h : Projects d) :
    (q : ℤ) ∣ (∑ i ∈ Finset.range q, (i : ℤ)) ∧
    (q : ℤ) ∣ 2 * (∑ i ∈ Finset.range q, (i : ℤ)^2) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact moments h

/-- Even noncyclic sets satisfying the thirteen tests require q coprime to six. -/
theorem projects_coprime_six {q : ℕ} (hq : 1 < q) {d : Fin q → Vec}
    (h : Projects d) : q.Coprime 6 := by
  letI : NeZero q := ⟨by omega⟩
  have qnz : (q : ℤ) ≠ 0 := by omega
  obtain ⟨⟨a,ha⟩, ⟨b,hb⟩⟩ := divides_moments h
  have odd : ¬ 2 ∣ q := by
    have t : (q : ℤ) - 1 = 2*a := by
      apply mul_left_cancel₀ qnz
      rw [← (formulas q).1, ha]
      ring
    omega
  have third : ¬ 3 ∣ q := by
    have t : ((q : ℤ) - 1) * (2*q - 1) = 3*b := by
      apply mul_left_cancel₀ qnz
      rw [← mul_assoc, ← (formulas q).2, show (6 : ℤ) = 3*2 by decide, mul_assoc,
        hb]
      ring
    rintro ⟨k,hk⟩
    have eq : (q : ℤ) = 3 * (k : ℤ) := by omega
    have bad : (3 : ℤ) ∣ 1 := by
      refine ⟨b - 6*k^2 + 3*k, ?_⟩
      rw [eq] at t
      linarith
    exact (by decide : ¬ (3 : ℤ) ∣ 1) bad
  exact (((show Nat.Prime 2 by decide).coprime_iff_not_dvd.mpr odd).symm).mul_right
    ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr third).symm

/-- Proposition 4, first assertion. The offsets are completely arbitrary. -/
theorem projection_lower_bound {q : ℕ} (hq : 1 < q) {d : Fin q → Vec}
    (h : Projects d) : 11 ≤ q := by
  have h8 := eight_offsets hq h
  have h6 := projects_coprime_six hq h
  by_contra low
  have cases : q = 8 ∨ q = 9 ∨ q = 10 := by omega
  rcases cases with rfl | rfl | rfl <;> exact (by decide : ¬ Nat.Coprime _ 6) h6

/-- The explicit direction (1,2,4) is the one used by `cyclic_separates`. -/
theorem direction_projects {q : ℕ} (hq : q.Coprime 210) :
    Projects (progression q direction) := by
  intro w hw i j eq
  have mem : ∀ k : Fin q, cyclic q (progression q direction k) := by
    intro k
    simpa [progression, direction, mul_comm] using contains_line (q : ℤ) k.val
  have hx := cyclic_separates (q := (q : ℤ)) (by simpa using hq)
      _ _ (mem j) (mem i) w hw ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq)
  have hdiff : (q : ℤ) ∣ (j.val : ℤ) - i.val := by
    simpa [progression, direction, sub] using hx.1
  exact standard ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdiff |>
    fun h => by simpa using h)

private theorem progression_dot {q : ℕ} (a w : Vec) (i : Fin q) :
    dot w (progression q a i) = i.val * dot w a := by
  simp only [dot, progression]
  ring

/-- For every nontrivial divisor p of q, compare indices 0 and q/p. -/
theorem progression_divisor {q p : ℕ} (hq : 1 < q) (hp : 1 < p) (div : p ∣ q)
    {a : Vec} (h : Projects (progression q a)) : 8 ≤ p := by
  obtain ⟨k,rfl⟩ := div
  have pos : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p*k)
  have lt : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp pos
  let i : Fin (p*k) := ⟨0, by omega⟩
  let j : Fin (p*k) := ⟨k, lt⟩
  apply eight (by omega) a
  intro w hw hd
  obtain ⟨u,hu⟩ := hd
  apply (show i ≠ j by simp [i, j, pos.ne])
  apply h w hw
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, progression_dot, progression_dot, hu]
  refine ⟨u, ?_⟩
  simp only [i,j,Nat.cast_zero,Nat.cast_mul]
  ring

/-- Proposition 4, cyclic assertion. The necessity argument allows any
integer direction, with arbitrary signs and no primitivity assumption. -/
theorem progression_iff {q : ℕ} (hq : 1 < q) :
    (∃ a, Projects (progression q a)) ↔ q.Coprime 210 := by
  refine ⟨?_, fun h => ⟨direction, direction_projects h⟩⟩
  rintro ⟨a,h⟩
  have small : ∀ p, Nat.Prime p → p < 8 → q.Coprime p := by
    intro p hp lt
    exact (hp.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_le_of_gt lt (progression_divisor hq hp.one_lt hd h)).symm
  exact Nat.Coprime.mul_right (projects_coprime_six hq h)
    ((small 5 (by decide) (by decide)).mul_right (small 7 (by decide) (by decide)))

/-- Both parts of Proposition 4, together with sharpness at eleven. -/
theorem proposition_four {q : ℕ} (hq : 1 < q) :
    (∀ d : Fin q → Vec, Projects d → 11 ≤ q) ∧
    ((∃ a, Projects (progression q a)) ↔ q.Coprime 210) ∧
    Projects (progression 11 direction) :=
  ⟨fun _ h => projection_lower_bound hq h, progression_iff hq, direction_projects (by decide)⟩

/-- An enumeration of exactly the residue classes of S. Different lifts
of the same class need only be represented once. -/
def Representatives {q : ℕ} (S : Vec → Prop) (d : Fin q → Vec) : Prop :=
  (∀ i, S (d i)) ∧
  (∀ i j, Multiple q (sub (d i) (d j)) → i = j) ∧
  ∀ x, S x → ∃ i, Multiple q (sub x (d i))

private theorem respects_dot {q : ℕ} {x y : Vec} (h : Multiple q (sub x y)) (w : Vec) :
    (dot w x : ZMod q) = (dot w y : ZMod q) := by
  apply Eq.symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dot_sub_right]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h.1 w.x)
    (dvd_mul_of_dvd_right h.2.1 w.y)) (dvd_mul_of_dvd_right h.2.2 w.z)

private theorem same_lift {x y z : Vec} {q : ℤ} (hx : Multiple q (sub x z))
    (hy : Multiple q (sub y z)) : Multiple q (sub x y) := by
  have cancel : ∀ a b c : ℤ, q ∣ a - c → q ∣ b - c → q ∣ a - b := by
    intro a b c ha hb
    simpa only [sub_sub_sub_cancel_right] using dvd_sub ha hb
  exact ⟨cancel _ _ z.x hx.1 hy.1, cancel _ _ z.y hx.2.1 hy.2.1, cancel _ _ z.z hx.2.2 hy.2.2⟩

/-- The finite projection tests are equivalent to the core's test on integer lifts. -/
theorem projects_iff_separates {q : ℕ} {S : Vec → Prop} {d : Fin q → Vec}
    (r : Representatives S d) : Projects d ↔ Separates q S := by
  constructor
  · intro h x y hx hy w hw e
    obtain ⟨i,hi⟩ := r.2.2 x hx
    obtain ⟨j,hj⟩ := r.2.2 y hy
    have eq : (dot w y : ZMod q) = (dot w x : ZMod q) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr e
    have eji : j = i := h w hw
      ((respects_dot hj w).symm.trans (eq.trans (respects_dot hi w)))
    subst j
    exact same_lift hi hj
  · intro h w hw i j e
    exact (r.2.1 j i (h _ _ (r.1 j) (r.1 i) w hw
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e))).symm

/-- For q distinct offsets including the origin, the projection tests supply
both the oddness hypothesis and the second offset for the rotation obstruction.
No cyclic structure is assumed. -/
theorem offset_obstruction {q : ℕ} (hq : 1 < q) {S : Vec → Prop} {d : Fin q → Vec}
    (rep : Representatives S d) (sep : Separates q S) (base : S zero)
    {r s : Vec} (proper : r ∈ rotations)
    (preserves : ∀ x, S x → S (move r s x))
    (aperiodic : NoTranslationPower r s) : r = identity ∧ s = zero := by
  have cop := projects_coprime_six hq ((projects_iff_separates rep).mpr sep)
  have hn : ¬ 2 ∣ q :=
    fun hv => Nat.not_coprime_of_dvd_of_dvd (d := 2) (by decide) hv (by decide) cop
  apply obstruction (q := (q : ℤ)) ⟨(q : ℤ)/2, by omega⟩ proper sep base _ preserves aperiodic
  by_contra h
  have every : ∀ i, Multiple q (sub (d i) zero) := by
    intro i
    rw [show sub (d i) zero = d i by simp [sub, zero]]
    exact Classical.byContradiction fun bad => h ⟨d i, rep.1 i, bad⟩
  have all_eq : ∀ i j, i = j := fun i j => rep.2.1 i j (same_lift (every i) (every j))
  have bad := all_eq ⟨0, by omega⟩ ⟨1, hq⟩
  exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val bad)

end Chair.Offsets
