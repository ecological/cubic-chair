import ChairReal.Panels
import Chair.AreaRule

/-!
# Edges have area zero in every plane chart

Fixing two different cube coordinates cuts out a line in space. In any
orthonormal plane chart at least one of the two equations has a nonzero
horizontal coefficient. Its zero set is null by taking one-dimensional
sections. This also covers charts transverse to the panel.
-/

namespace Chair.Spatial.RealSpace
open Chair.Orthant MeasureTheory Set


private theorem line_null (p a b t : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    volume {z : ℝ × ℝ | p + (a * z.1 + b * z.2) = t} = 0 := by
  rw [Measure.volume_eq_prod]
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_not.mpr hb)
    have hs : {x : ℝ | p + a * x = t}.Subsingleton := by
      intro x hx y hy
      exact mul_left_cancel₀ ha (add_left_cancel (hx.trans hy.symm))
    apply measure_mono_null (t := {x : ℝ | p + a * x = t} ×ˢ (univ : Set ℝ))
    · intro z hz
      exact ⟨by simpa only [hb, zero_mul, add_zero, mem_setOf_eq] using hz, mem_univ _⟩
    · rw [Measure.prod_prod, hs.measure_zero volume, zero_mul]
  · apply Measure.measure_prod_null_of_ae_null
    · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
    · apply Filter.Eventually.of_forall
      intro x
      apply Set.Subsingleton.measure_zero
      intro y hy z hz
      change p + (a * x + b * y) = t at hy
      change p + (a * x + b * z) = t at hz
      exact mul_left_cancel₀ hb (add_left_cancel (add_left_cancel (hy.trans hz.symm)))

private def visible (c : Cube ℝ) (i : Fin 3) : Prop := c.A i 0 ≠ 0 ∨ c.A i 1 ≠ 0

private theorem one_visible (c : Cube ℝ) (i j : Fin 3) (hne : j ≠ i) :
    visible c i ∨ visible c j := by
  by_contra bad
  simp only [visible, not_or, not_not] at bad
  obtain ⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩ := bad
  have a := c.orth i i
  have b := c.orth j j
  have d := c.orth j i
  simp [dot, hi0, hi1, hj0, hj1, hne] at a b d
  rcases d with h | h
  · simp [h] at b
  · simp [h] at a

private theorem row_null (c : Cube ℝ) (i : Fin 3) (t : ℝ) (h : visible c i) :
    volume {z | c.coord (planePoint z) i = t} = 0 := by
  have eq (z : ℝ × ℝ) :
      c.coord (planePoint z) i = c.p i + (c.A i 0 * z.1 + c.A i 1 * z.2) := by
    change c.p i + (c.A i 0 * z.1 + c.A i 1 * z.2 + c.A i 2 * 0) = _
    rw [mul_zero, add_zero]
  simp_rw [eq]
  exact line_null _ _ _ _ h

theorem edge_null (c : Cube ℝ) (i j : Fin 3) (hne : j ≠ i) (s t : ℝ) :
    volume {z | c.coord (planePoint z) i = s ∧ c.coord (planePoint z) j = t} = 0 := by
  rcases one_visible c i j hne with h | h
  · exact measure_mono_null (fun _ hz => hz.1) (row_null c i s h)
  · exact measure_mono_null (fun _ hz => hz.2) (row_null c j t h)

theorem panel_edges_null (c : Cube ℝ) (i : Fin 3) (b : Bool) :
    volume {z | planePoint z ∈ panel c i b ∧ ¬ FaceInterior c i b (planePoint z)} = 0 := by
  let E := fun (j : {j : Fin 3 // j ≠ i}) (t : ℝ) =>
    {z | c.coord (planePoint z) i = (if b then 1 else 0) ∧ c.coord (planePoint z) j = t}
  apply measure_mono_null (t := ⋃ j, E j 0 ∪ E j 1)
  · rintro z ⟨⟨hp, hs⟩, hn⟩
    by_contra he
    apply hn
    refine ⟨hp, fun j hj => ?_⟩
    have hx := hs j hj
    have avoid : z ∉ E ⟨j,hj⟩ 0 ∪ E ⟨j,hj⟩ 1 :=
      fun h => he (mem_iUnion.mpr ⟨⟨j,hj⟩, h⟩)
    exact ⟨lt_of_le_of_ne hx.1 (fun e => avoid (.inl ⟨hp, e.symm⟩)),
      lt_of_le_of_ne hx.2 (fun e => avoid (.inr ⟨hp, e⟩))⟩
  · exact measure_iUnion_null fun j => measure_union_null
      (edge_null c i j j.property _ 0) (edge_null c i j j.property _ 1)

theorem closed_disagreement_iff (c d : Cube ℝ) (i j : Fin 3) (b e : Bool) (D : Prop) :
    volume {z | planePoint z ∈ panel c i b ∧ planePoint z ∈ panel d j e ∧ D} = 0 ↔
    volume {z | FaceInterior c i b (planePoint z) ∧ FaceInterior d j e (planePoint z) ∧ D} = 0 := by
  constructor
  · intro h
    apply measure_mono_null _ h
    rintro z ⟨⟨a, h₁⟩, ⟨k, h₂⟩, hd⟩
    exact ⟨⟨a, fun p hp => Ioo_subset_Icc_self (h₁ p hp)⟩,
      ⟨k, fun p hp => Ioo_subset_Icc_self (h₂ p hp)⟩, hd⟩
  · intro h
    apply measure_mono_null _ (measure_union_null h
      (measure_union_null (panel_edges_null c i b) (panel_edges_null d j e)))
    rintro z ⟨a, k, hd⟩
    by_cases ha : FaceInterior c i b (planePoint z)
    · by_cases hk : FaceInterior d j e (planePoint z)
      · exact .inl ⟨ha, hk, hd⟩
      · exact .inr (.inr ⟨k, hk⟩)
    · exact .inr (.inl ⟨a, ha⟩)

end Chair.Spatial.RealSpace
