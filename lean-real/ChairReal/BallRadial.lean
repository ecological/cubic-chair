import ChairReal.Euclidean
import Mathlib.Tactic.Linarith

/-!
# Rescaling rays and pasting along a fixed overlap

A gauge here only has to be continuous, positive off the origin, and homogeneous
for positive scalars. Its sublevel set need not be convex. This matters when
one corner cube is removed from a box. A continuous bijection on a compact
solid suffices. Only the forward map needs a bound at the origin.
-/
noncomputable section

namespace Chair.BallTopology
open Chair.Spatial.RealSpace Set

structure Radius where
  val : E3 → ℝ
  cont : Continuous val
  zero : val 0 = 0
  pos : ∀ x, x ≠ 0 → 0 < val x
  hom : ∀ (r : ℝ), 0 < r → ∀ x, val (r • x) = r * val x

namespace Radius

def body (h : Radius) (c : E3) : Set E3 := {x | h.val (x - c) ≤ 1}

theorem closed (h : Radius) (c : E3) : IsClosed (h.body c) :=
  isClosed_le (h.cont.comp (continuous_id.sub continuous_const)) continuous_const

def rescale (h k : Radius) (x : E3) : E3 := (h.val x / k.val x) • x

private theorem value (h k : Radius) (x : E3) :
    k.val (h.rescale k x) = h.val x := by
  by_cases e : x = 0
  · simp [e, rescale, h.zero, k.zero]
  have hp := h.pos x e
  have kp := k.pos x e
  rw [rescale, k.hom _ (div_pos hp kp), div_mul_cancel₀ _ kp.ne']

private theorem undo (h k : Radius) (x : E3) :
    k.rescale h (h.rescale k x) = x := by
  by_cases e : x = 0
  · simp [e, rescale]
  have hp := h.pos x e
  have kp := k.pos x e
  rw [rescale, value, rescale, h.hom _ (div_pos hp kp), smul_smul,
    div_mul_eq_mul_div, mul_comm (h.val x), div_self (mul_pos (div_pos hp kp) hp).ne']
  rw [one_smul]

private theorem continuous_rescale (h k : Radius) (bd : ∀ x, h.val x ≤ 2 * k.val x) :
    Continuous (h.rescale k) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases e : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε he
    refine ⟨ε / 2, half_pos he, ?_⟩
    intro y hy
    by_cases ey : y = 0
    · simpa [ey] using he
    rw [dist_zero_right] at hy
    have kp := k.pos y ey
    have r := div_pos (h.pos y ey) kp
    have b := (div_le_iff₀ kp).mpr (bd y)
    simp only [rescale, smul_zero, dist_zero_right, norm_smul_of_nonneg r.le]
    linarith [mul_le_mul_of_nonneg_right b (norm_nonneg y)]
  exact (h.cont.continuousAt.div k.cont.continuousAt (k.pos x e).ne').smul continuousAt_id

def move (h k : Radius) (c d x : E3) : E3 := h.rescale k (x - c) + d

theorem continuous_move (h k : Radius) (c d : E3) (bd : ∀ x, h.val x ≤ 2 * k.val x) :
    Continuous (h.move k c d) :=
  ((h.continuous_rescale k bd).comp (continuous_id.sub continuous_const)).add continuous_const

theorem fixed (h k : Radius) (c x : E3) (eq : h.val (x - c) = k.val (x - c)) :
    h.move k c c x = x := by
  by_cases e : x - c = 0
  · simp [move, rescale, sub_eq_zero.mp e]
  rw [move, rescale, eq, div_self (k.pos _ e).ne', one_smul, sub_add_cancel]

theorem bij (h k : Radius) (c d : E3) :
    BijOn (h.move k c d) (h.body c) (k.body d) := by
  have inv (p q : Radius) (a b x : E3) : q.move p b a (p.move q a b x) = x := by
    rw [move, move, add_sub_cancel_right, undo, sub_add_cancel]
  have into (p q : Radius) (a b : E3) : MapsTo (p.move q a b) (p.body a) (q.body b) := by
    intro x hx
    change q.val (p.move q a b x - b) ≤ 1
    rw [move, add_sub_cancel_right, value]
    exact hx
  refine ⟨into _ _ _ _, ?_, ?_⟩
  · intro x _ y _ eq
    rw [← inv h k c d x, ← inv h k c d y, eq]
  · intro y hy
    exact ⟨k.move h d c y, into k h d c hy, inv k h d c y⟩

end Radius

theorem compact_equiv {s t : Set E3} {f : E3 → E3}
    (hs : IsCompact s) (hc : ContinuousOn f s) (hb : BijOn f s t) :
    Nonempty (s ≃ₜ t) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have cont : Continuous (hb.equiv f) :=
    (continuousOn_iff_continuous_restrict.mp hc).subtype_mk (fun x => hb.mapsTo x.property)
  exact ⟨cont.homeoOfEquivCompactToT2⟩

/-- Paste a shrinkage of the first closed piece to the identity on a second
closed piece. The retained part contains their entire intersection pointwise. -/
theorem paste {s t u : Set E3} {f : E3 → E3}
    (compact : IsCompact (s ∪ u)) (hs : IsClosed s) (hu : IsClosed u)
    (sub : t ⊆ s) (hc : Continuous f) (hb : BijOn f s t)
    (fix : ∀ x ∈ s, x ∈ u → f x = x) : Nonempty (↥(s ∪ u) ≃ₜ ↥(t ∪ u)) := by
  classical
  let g := s.piecewise f id
  have gs : EqOn g f s := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have gu : EqOn g id u := by
    intro x hx
    by_cases a : x ∈ s
    · exact (gs a).trans (fix x a hx)
    · exact piecewise_eq_of_notMem _ _ _ a
  have gc : ContinuousOn g (s ∪ u) :=
    (hc.continuousOn.congr gs).union_of_isClosed
      (continuous_id.continuousOn.congr gu) hs hu
  have gin : MapsTo g s t := fun _ hx => (gs hx).symm ▸ hb.mapsTo hx
  have gsur : SurjOn g s t := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hb.surjOn hy
    exact ⟨x, hx, (gs hx).trans hxy⟩
  have refl (x : E3) (hx : x ∈ s ∪ u) : g x ∈ s ↔ x ∈ s := by
    by_cases h : x ∈ s
    · exact iff_of_true (sub (gin h)) h
    · rw [gu (hx.resolve_left h)]
      rfl
  apply compact_equiv compact gc
  refine ⟨?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact Or.inl (gin hx)
    · exact Or.inr (show g x ∈ u by rw [gu hx]; exact hx)
  · intro x hx y hy he
    have iff : x ∈ s ↔ y ∈ s := by rw [← refl x hx, ← refl y hy, he]
    by_cases h : x ∈ s
    · exact hb.injOn h (iff.mp h) ((gs h).symm.trans (he.trans (gs (iff.mp h))))
    · exact (gu (hx.resolve_left h)).symm.trans (he.trans (gu (hy.resolve_left (mt iff.mpr h))))
  · rintro y (hy | hy)
    · obtain ⟨x, hx, eq⟩ := gsur hy
      exact ⟨x, Or.inl hx, eq⟩
    · exact ⟨y, Or.inr hy, gu hy⟩

end Chair.BallTopology
