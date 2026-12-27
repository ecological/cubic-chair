import Chair.SpaceDefs
import Chair.OrderField

/-!
# Closedness of a cube in an arbitrary orthonormal frame (§16)

If one defining slab inequality fails, it fails throughout an open
coordinate box. We construct the box by splitting the available
interval among the three summands of the linear functional.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Field.IsOrdered in
private theorem scalar_interval {a b m x : R} (ha : a < m*x) (hb : m*x < b) :
    ∃ l h : R, (l < x ∧ x < h) ∧ ∀ y, l < y → y < h → a < m*y ∧ m*y < b := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [CommSemiring.mul_comm m x] at ha hb
    refine ⟨b*m⁻¹,a*m⁻¹,⟨(mul_inv_lt_iff_mul_lt_of_neg _ _ hm).mpr hb,
      (lt_mul_inv_iff_lt_mul_of_neg _ _ hm).mpr ha⟩,?_⟩
    intro y hy hz
    rw [CommSemiring.mul_comm m y]
    exact ⟨(lt_mul_inv_iff_lt_mul_of_neg _ _ hm).mp hz,(mul_inv_lt_iff_mul_lt_of_neg _ _ hm).mp hy⟩
  · rw [Semiring.zero_mul] at ha hb
    have : (0:R) < 1 := OrderedRing.zero_lt_one
    refine ⟨x-1,x+1,by grind,?_⟩
    intro y _ _
    rw [Semiring.zero_mul]
    exact ⟨ha,hb⟩
  · rw [CommSemiring.mul_comm m x] at ha hb
    refine ⟨a*m⁻¹,b*m⁻¹,⟨(mul_inv_lt_iff_lt_mul _ _ hm).mpr ha,
      (lt_mul_inv_iff_mul_lt _ _ hm).mpr hb⟩,?_⟩
    intro y hy hz
    rw [CommSemiring.mul_comm m y]
    exact ⟨(mul_inv_lt_iff_lt_mul _ _ hm).mp hy,(lt_mul_inv_iff_mul_lt _ _ hm).mp hz⟩

private theorem split_interval {a b m x : R} (ha : a < m+x) (hb : m+x < b) :
    ∃ l h j k : R, (l < m ∧ m < h) ∧ (j < x ∧ x < k) ∧
      ∀ u v, l < u ∧ u < h → j < v ∧ v < k → a < u+v ∧ u+v < b := by
  obtain ⟨l,hl1,hl2⟩ := field_laws.between (a-x) m (by grind)
  obtain ⟨h,hh1,hh2⟩ := field_laws.between m (b-x) (by grind)
  refine ⟨l,h,a-l,b-h,⟨hl2,hh1⟩,by grind,?_⟩
  intro u v uv wx
  grind

private def triple (x y z : R) : Ray R := fun i => if i = 0 then x else if i = 1 then y else z

theorem dot_box {a b : R} {m x : Ray R} (ha : a < dot m x) (hb : dot m x < b) :
    ∃ l h, Box l h x ∧ ∀ y, Box l h y → a < dot m y ∧ dot m y < b := by
  unfold dot at ha hb
  obtain ⟨_,_,_,_,⟨hab,hba⟩,⟨h2,k2⟩,joint⟩ := split_interval ha hb
  obtain ⟨_,_,_,_,⟨h0,k0⟩,⟨h1,k1⟩,pair⟩ := split_interval hab hba
  obtain ⟨l0,u0,hx0,ok0⟩ := scalar_interval h0 k0
  obtain ⟨l1,u1,hx1,ok1⟩ := scalar_interval h1 k1
  obtain ⟨l2,u2,hx2,ok2⟩ := scalar_interval h2 k2
  refine ⟨triple l0 l1 l2,triple u0 u1 u2,?_,?_⟩
  · intro i
    have hi : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases hi i with rfl|rfl|rfl
    · exact hx0
    · exact hx1
    · exact hx2
  · intro y hy
    exact joint _ _ (pair _ _ (ok0 _ (hy 0).1 (hy 0).2) (ok1 _ (hy 1).1 (hy 1).2))
      (ok2 _ (hy 2).1 (hy 2).2)

theorem coord_box {c : Cube R} {i : Fin 3} {x : Ray R} {a b : R}
    (ha : a < c.coord x i) (hb : c.coord x i < b) :
    ∃ l h, Box l h x ∧ ∀ y, Box l h y → a < c.coord y i ∧ c.coord y i < b := by
  unfold Cube.coord at ha hb
  obtain ⟨l,h,hx,ok⟩ := dot_box (a := a-c.p i) (b := b-c.p i)
    (m := c.A i) (x := x) (by grind) (by grind)
  refine ⟨l,h,hx,?_⟩
  intro y hy
  have := ok y hy
  unfold Cube.coord
  grind

theorem cube_closed (c : Cube R) : Closed c.contains := by
  intro x hx
  have bad : ∃ i, ¬ (0 ≤ c.coord x i ∧ c.coord x i ≤ 1) := by
    apply Classical.byContradiction
    exact fun h => hx (fun i => Classical.byContradiction (fun hn => h ⟨i,hn⟩))
  obtain ⟨i,hi⟩ := bad
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  by_cases low : c.coord x i < 0
  · obtain ⟨l,h,hx,ok⟩ := coord_box (a := c.coord x i-1) (by grind) low
    exact ⟨l,h,hx,fun y hy hc => not_lt_of_ge (hc i).1 (ok y hy).2⟩
  · have high : 1 < c.coord x i := by grind
    obtain ⟨l,h,hx,ok⟩ := coord_box (b := c.coord x i+1) high (by grind)
    exact ⟨l,h,hx,fun y hy hc => not_lt_of_ge (hc i).2 (ok y hy).1⟩

end Chair.Spatial
