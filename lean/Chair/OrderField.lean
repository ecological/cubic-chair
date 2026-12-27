import Chair.Cone

/-!
# Ordered fields for the corner argument (§16)

All scalar assumptions of the cone and orthant lemmas follow from the
standard ordered field laws. A strict inequality persists along an
affine line for all sufficiently small positive parameters.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem ratio_pos (a b : R) (ha : 0 < a) (hb : 0 < b) :
    ∃ t : R, 0 < t ∧ b * t = a := by
  refine ⟨b⁻¹ * a,OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr hb) ha,?_⟩
  rw [← Semiring.mul_assoc,Field.mul_inv_cancel (Preorder.ne_of_gt hb),Semiring.one_mul]

theorem field_laws : LineLaws R where
  distinct := Field.zero_ne_one
  zero_add := by intros; grind
  add_zero := Semiring.add_zero
  mul_zero := Semiring.mul_zero
  mul_one := Semiring.mul_one
  add_mono := OrderedAdd.add_le_add
  mul_mono := fun h k => OrderedRing.mul_le_mul_of_nonneg_left k h
  zero_product := Field.of_mul_eq_zero
  add_neg := by intros; grind
  neg_mul := Ring.neg_mul
  mul_neg := Ring.mul_neg
  neg_add := by intros; grind
  neg_neg := by intros; grind
  between := by
    intro a b h
    have one : (0:R) < 1 := OrderedRing.zero_lt_one
    obtain ⟨t,ht,he⟩ := ratio_pos (b-a) (1+1) (by grind) (by grind)
    rw [Semiring.right_distrib,Semiring.one_mul] at he
    exact ⟨a+t,by grind,by grind⟩
  translate := by intros; grind
  negPos := OrderedAdd.neg_pos_iff.mpr
  ratio := ratio_pos

theorem small_linear (a b d : R) (ha : a < b) :
    ∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → a + d * t < b := by
  by_cases hd : 0 < d
  · obtain ⟨ε,hε,he⟩ := ratio_pos (b-a) d (by grind) hd
    refine ⟨ε,hε,?_⟩
    intro t _ h
    have k := OrderedRing.mul_lt_mul_of_pos_left h hd
    rw [he] at k
    grind
  · refine ⟨1,OrderedRing.zero_lt_one,?_⟩
    intro t ht _
    have k := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hd) (le_of_lt ht)
    grind

end Chair.Spatial
