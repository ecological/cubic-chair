import Chair.CenterSpace

/-!
# Recovering centers from the unmarked solids

In any orientation the bounding cube center is the unique point at
squared distance at most three from every point of the chair. Two
opposite vertices of the bounding cube still belong to the chair.
Their squared distances to a candidate center add to six plus twice
the squared distance of that candidate from the actual center.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- A single closed chair, with all labels and internal seams forgotten. -/
def Solid (a : Cube R) (x : Ray R) : Prop :=
  ∃ v ∈ V, (part a v).contains x

/-- Translation preserves the family of unmarked solids in both directions. -/
def SolidPeriod (H : Cube R → Prop) (v : Ray R) : Prop :=
  ∀ S : Ray R → Prop, (∃ a, H a ∧ Solid a = S) ↔
    ∃ a, H a ∧ ∀ x, Solid a (fun i => x i + v i) ↔ S x

def distanceSq (x y : Ray R) : R :=
  dot (fun i => x i - y i) (fun i => x i - y i)

private def tip (R : Type u) [Field R] : Ray R := fun i => if i = 2 then -1 else 1

private theorem tips (a : Cube R) :
    Solid a (seedInv a (tip R)) ∧ Solid a (seedInv a (opposite (tip R))) := by
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  constructor
  · refine ⟨⟨1,1,-1⟩,by decide,?_⟩
    intro i
    have sign : component ⟨1,1,-1⟩ i = if i = 2 then -1 else 1 :=
      (show ∀ j, component ⟨1,1,-1⟩ j = if j = 2 then -1 else 1 by decide) i
    have e := congrFun (coord_seedInv a (tip R)) i
    simp only [Cube.coord,part,sign,tip] at e ⊢
    split <;> grind
  · refine ⟨⟨-1,-1,1⟩,by decide,?_⟩
    intro i
    have sign : component ⟨-1,-1,1⟩ i = if i = 2 then 1 else -1 :=
      (show ∀ j, component ⟨-1,-1,1⟩ j = if j = 2 then 1 else -1 by decide) i
    have e := congrFun (coord_seedInv a (opposite (tip R))) i
    simp only [Cube.coord,part,sign,opposite,tip] at e ⊢
    split <;> grind

private theorem solid_bound {a : Cube R} {y : Ray R} (h : Solid a y) :
    distanceSq origin (a.coord y) ≤ 3 := by
  obtain ⟨v,_,hit⟩ := h
  have bound (i : Fin 3) : a.coord y i * a.coord y i ≤ 1 := by
    have small : -1 ≤ a.coord y i ∧ a.coord y i ≤ 1 := by
      have e := hit i
      simp only [part,Cube.coord] at e ⊢
      split at e <;> grind
    have nonneg := OrderedRing.mul_nonneg (show 0 ≤ 1 - a.coord y i by grind)
      (show 0 ≤ 1 + a.coord y i by grind)
    have eq (z : R) : (1 - z) * (1 + z) = 1 - z*z := by grind
    rw [eq] at nonneg
    grind
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  simp only [distanceSq,origin,dot]
  grind

private theorem between_tips {x : Ray R}
    (h : distanceSq x (tip R) ≤ 3) (k : distanceSq x (opposite (tip R)) ≤ 3) :
    x = origin := by
  have sum : distanceSq x (tip R) + distanceSq x (opposite (tip R)) =
      6 + 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    simp [distanceSq,dot,opposite,tip]
    grind
  have a : 0 ≤ x 0 ^ 2 := OrderedRing.sq_nonneg
  have b : 0 ≤ x 1 ^ 2 := OrderedRing.sq_nonneg
  have c : 0 ≤ x 2 ^ 2 := OrderedRing.sq_nonneg
  funext i
  apply Classical.byContradiction
  intro e
  have pos : 0 < x i ^ 2 := OrderedRing.sq_pos e
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> grind

/-- This characterization of the center uses only the closed set. -/
theorem solid_center (a : Cube R) (x : Ray R) :
    a.coord x = origin ↔ ∀ y, Solid a y → distanceSq x y ≤ 3 := by
  have iso (y : Ray R) : distanceSq (a.coord x) (a.coord y) = distanceSq x y :=
    coord_distance a x y
  constructor
  · intro e y hy
    rw [← iso,e]
    exact solid_bound hy
  · intro h
    have b := h _ (tips a).1
    have c := h _ (tips a).2
    rw [← iso,coord_seedInv] at b c
    exact between_tips b c

private theorem translate_center {a b : Cube R} {v : Ray R}
    (tr : ∀ y, Solid b (fun i => y i + v i) ↔ Solid a y) (x : Ray R) :
    a.coord x = origin ↔ b.coord (fun i => x i + v i) = origin := by
  have iso (y : Ray R) : distanceSq (fun i => x i + v i) (fun i => y i + v i) =
      distanceSq x y := by
    have e : (fun i => x i + v i - (y i + v i)) = (fun i => x i - y i) := by
      funext i
      grind
    rw [distanceSq,e]
    rfl
  rw [solid_center,solid_center]
  constructor
  · intro h z hz
    obtain ⟨y,rfl⟩ : ∃ y : Ray R, (fun i => y i + v i) = z := by
      refine ⟨fun i => z i - v i,?_⟩
      funext i
      grind
    rw [iso]
    exact h y ((tr y).mp hz)
  · intro h y hy
    rw [← iso]
    exact h _ ((tr y).mpr hy)

theorem SolidPeriod.centers {H : Cube R → Prop} {v : Ray R} (per : SolidPeriod H v) :
    ∀ x, Center H x ↔ Center H (fun i => x i + v i) := by
  intro x
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨b,hb,tr⟩ := (per (Solid a)).mp ⟨a,ha,rfl⟩
    exact ⟨b,hb,(translate_center tr x).mp e⟩
  · rintro ⟨b,hb,e⟩
    obtain ⟨a,ha,tr⟩ := (per (fun y => Solid b (fun i => y i + v i))).mpr
      ⟨b,hb,fun _ => Iff.rfl⟩
    have h (y : Ray R) : Solid b (fun i => y i + v i) ↔ Solid a y := by rw [tr]
    exact ⟨a,ha,(translate_center h x).mpr e⟩

end Chair.Spatial
