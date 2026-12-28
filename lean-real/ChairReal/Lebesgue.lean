import Chair.SpatialBinary
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Real floors and genuine planar Lebesgue measure for the spatial theorem

Use product Lebesgue measure, with no measurability restriction on subsets
of a null set. This module needs neither a preassigned grid nor pointwise
agreement of exposed faces.
-/

namespace Chair.Spatial.RealSpace
open Chair.Census MeasureTheory Set

def planarNull (S : ℝ × ℝ → Prop) : Prop := volume {z | S z} = 0

theorem real_floor : HasFloor ℝ := by
  intro x
  exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩

theorem null_empty : planarNull (fun _ => False) := measure_empty

theorem null_laws : PlaneNull planarNull where
  downward := fun _ _ h sub => measure_mono_null (fun z hz => sub z hz) h
  rectangle := by
    intro a b c d hab hcd
    change volume (Ioo a b ×ˢ Ioo c d) ≠ 0
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne'

/-- Real-coordinate existence, registration and aperiodicity. -/
theorem real_binary :
    BinaryTiling planarNull (Realized ℝ limitTiling) ∧
    ∀ H : Cube ℝ → Prop, BinaryTiling planarNull H → SpatialConclusions H :=
  spatial_binary real_floor null_laws null_empty

end Chair.Spatial.RealSpace
