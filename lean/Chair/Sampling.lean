import Chair.OrderField

/-!
# A finite set of sample points for local finiteness

One point covers the closed interval of radius 1/16 with error strictly
below 1/8. Six doublings cover the interval of radius four. Taking three
copies gives a finite grid without a compactness or floor axiom.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private def Net (r : R) : Prop :=
  ∃ L : List R, ∀ x : R, -r ≤ x → x ≤ r → ∃ y ∈ L, -1 < 8 * (y-x) ∧ 8 * (y-x) < 1

private theorem double_net {r : R} (h : Net r) : Net (r+r) := by
  obtain ⟨L,cover⟩ := h
  refine ⟨L.map (fun y => y-r) ++ L.map (fun y => y+r),?_⟩
  intro x lo hi
  rcases le_total (a := x) (b := 0) with k|k
  · obtain ⟨y,hy,he⟩ := cover (x+r) (by grind) (by grind)
    refine ⟨y-r,List.mem_append_left _ (List.mem_map.mpr ⟨y,hy,rfl⟩),?_⟩
    rw [show y-r-x = y-(x+r) by grind]
    exact he
  · obtain ⟨y,hy,he⟩ := cover (x-r) (by grind) (by grind)
    refine ⟨y+r,List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩),?_⟩
    rw [show y+r-x = y-(x-r) by grind]
    exact he

theorem finite_net :
    ∃ L : List R, ∀ x : R, -4 ≤ x → x ≤ 4 → ∃ y ∈ L, -1 < 8 * (y-x) ∧ 8 * (y-x) < 1 := by
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  obtain ⟨r,_,eq⟩ := (field_laws (R := R)).ratio 1 16 one (by grind)
  have start : Net r := by
    refine ⟨[0],?_⟩
    intro x lo hi
    exact ⟨0,by simp,by grind⟩
  have h := double_net (double_net (double_net (double_net (double_net (double_net start)))))
  change Net (4:R)
  have move {x y : R} (a : Net x) (e : x = y) : Net y := e ▸ a
  apply move h
  grind

private def point (a b c : R) : Ray R :=
  fun i => if i = 0 then a else if i = 1 then b else c

theorem finite_net3 :
    ∃ L : List (Ray R), ∀ x : Ray R, (∀ i, -4 ≤ x i ∧ x i ≤ 4) →
      ∃ y ∈ L, ∀ i, -1 < 8 * (y i - x i) ∧ 8 * (y i - x i) < 1 := by
  obtain ⟨L,cover⟩ := finite_net (R := R)
  refine ⟨L.flatMap (fun a => L.flatMap (fun b => L.map (point a b))),?_⟩
  intro x hx
  obtain ⟨a,ha,ea⟩ := cover (x 0) (hx 0).1 (hx 0).2
  obtain ⟨b,hb,eb⟩ := cover (x 1) (hx 1).1 (hx 1).2
  obtain ⟨c,hc,ec⟩ := cover (x 2) (hx 2).1 (hx 2).2
  refine ⟨point a b c,List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr
    ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩,?_⟩
  intro i
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl
  · exact ea
  · exact eb
  · exact ec

end Chair.Spatial
