import Chair.Rotations

/-!
# The cyclic construction from §11

This module proves separation for every allowed modulus, including composite
moduli. We use all lifts in the integer lattice, as in the rotation theorem.
The proof does not address the packing of the geometric network regions.
-/

namespace Chair.Offsets
open Chair.Dissection Chair.Rotations

def direction : Vec := ⟨1,2,4⟩

/-- The lifts of (j, 2j, 4j) modulo q are characterized by their first coordinate. -/
def cyclic (q : Int) (v : Vec) : Prop := q ∣ v.y - 2*v.x ∧ q ∣ v.z - 4*v.x

theorem contains_line (q j : Int) : cyclic q ⟨j,2*j,4*j⟩ := by
  simp [cyclic]

/-- Even 4 and 6 divide 210². This lets us cancel each coefficient uniformly. -/
theorem coefficients : ∀ w ∈ axes, 1 ≤ (dot w direction).natAbs ∧
    (dot w direction).natAbs ≤ 7 ∧ (dot w direction).natAbs ∣ 210^2 := by
  decide +kernel

theorem cancel {q x : Int} (hq : q.natAbs.Coprime 210) {w : Vec} (hw : w ∈ axes)
    (div : q ∣ dot w direction * x) : q ∣ x := by
  have cop := Nat.Coprime.coprime_dvd_right (coefficients w hw).2.2 (hq.pow_right 2)
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at div
  exact Int.natAbs_dvd_natAbs.mp (cop.dvd_of_dvd_mul_left div)

theorem cyclic_separates {q : Int} (hq : q.natAbs.Coprime 210) :
    Separates q (cyclic q) := by
  intro x y hx hy w hw eq
  have dy := Int.dvd_sub hx.1 hy.1
  have dz := Int.dvd_sub hx.2 hy.2
  have dx : q ∣ x.x - y.x := by
    apply cancel hq hw
    have h := Int.dvd_sub (Int.dvd_sub eq (Int.dvd_mul_of_dvd_right (b := w.y) dy))
      (Int.dvd_mul_of_dvd_right (b := w.z) dz)
    rw [show dot w direction * (x.x - y.x) =
      dot w x - dot w y - w.y * (x.y - 2*x.x - (y.y - 2*y.x)) -
        w.z * (x.z - 4*x.x - (y.z - 4*y.x)) by
          simp only [dot, direction]
          grind]
    exact h
  have a := Int.dvd_add dy (Int.dvd_mul_of_dvd_right (b := 2) dx)
  have b := Int.dvd_add dz (Int.dvd_mul_of_dvd_right (b := 4) dx)
  rw [show x.y - 2*x.x - (y.y - 2*y.x) + 2*(x.x - y.x) = x.y - y.y by omega] at a
  rw [show x.z - 4*x.x - (y.z - 4*y.x) + 4*(x.x - y.x) = x.z - y.z by omega] at b
  exact ⟨dx, a, b⟩

theorem admissible_odd {q : Int} (hq : q.natAbs.Coprime 210) :
    ∃ k, q = 2*k+1 := by
  have hn : ¬ (2 : Int) ∣ q := by
    intro h
    exact Nat.not_coprime_of_dvd_of_dvd (d := 2) (by decide)
      (Int.natAbs_dvd_natAbs.mpr h) (by decide) hq
  refine ⟨q/2, ?_⟩
  omega

theorem cyclic_obstruction {q : Int} {r s : Vec} (large : 1 < q)
    (hq : q.natAbs.Coprime 210) (proper : r ∈ rotations)
    (preserves : ∀ x, cyclic q x → cyclic q (move r s x))
    (aperiodic : NoTranslationPower r s) :
    r = identity ∧ s = zero := by
  apply obstruction (admissible_odd hq) proper (cyclic_separates hq)
    (by simp [zero, cyclic]) _ preserves aperiodic
  refine ⟨direction, by simp [cyclic, direction], ?_⟩
  intro h
  have hd : q ∣ 1 := h.1
  have hle := Nat.le_of_dvd (by decide : 0 < (1 : Int).natAbs) (Int.natAbs_dvd_natAbs.mpr hd)
  omega

end Chair.Offsets
