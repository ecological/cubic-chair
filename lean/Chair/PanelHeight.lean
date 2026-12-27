import Chair.PanelAxes
import Chair.SeedChart
import Chair.FacePatch

/-!
# Which side of the cube lies in the panel plane?

A signed local coordinate points either toward or away from the plane.
Over the closed unit cell it changes by exactly one between the two
horizontal ends. Thus an interior point of any face in the plane
identifies the original local axis and the endpoint of its interval.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels Chair.Rotations

private theorem down_unique (i j : Fin 3) (f g : Bool) :
    down i f = down j g → i = j ∧ f = g :=
  (show ∀ a b : Fin 3, ∀ u v, down a u = down b v → a = b ∧ u = v
    by decide +kernel) i j f g

def reach (c : Cube R) (k : Fin 3) (b : Bool) (x : Ray R) : R :=
  if b then c.coord x k else 1 - c.coord x k

private theorem reach_bounds {c : Cube R} {z : Ray R} (hz : c.contains z)
    (k : Fin 3) (b : Bool) : 0 ≤ reach c k b z ∧ reach c k b z ≤ 1 := by
  have line := hz k
  unfold reach
  split <;> grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem reach_delta {c : Cube R} {l : Ray R} {k t : Fin 3} {b g : Bool}
    (hc : ∀ y, c.coord y k = if b = g then y t - l t else 1 - (y t - l t))
    (y z : Ray R) : reach c k b y - reach c k b z =
      if g then y t - z t else z t - y t := by
  simp only [reach,hc]
  cases b <;> cases g <;> grind

private theorem vertical_delta {s c : Cube R} {x : Vec} {d : Fin 3 → Vec}
    {l : Ray R} {k t : Fin 3} {b g : Bool} (ax : PanelAxes s x d)
    (hc : ∀ y, c.coord y k = if b = g then y t - l t else 1 - (y t - l t))
    (above : Bool) (hd : d 2 = down t (if above then g else !g)) (y z : Ray R) :
    reach (toSeed s c) k b y - reach (toSeed s c) k b z =
      if above then z 2 - y 2 else y 2 - z 2 := by
  obtain ⟨σ,_,_,f,dirs,coord⟩ := ax
  obtain ⟨i,e⟩ := down_unique _ _ _ _ ((dirs 2).symm.trans hd)
  have atPoint (u : Ray R) := (congrFun (coord_seedInv s u) 2).symm.trans (coord (seedInv s u) 2)
  have u := atPoint y
  have v := atPoint z
  rw [i,e] at u v
  simp only [reach,toSeed_coord]
  change reach c k b (seedInv s y) - reach c k b (seedInv s z) = _
  rw [reach_delta hc]
  cases above <;> cases g <;> grind

theorem face_slot {s c : Cube R} {x : Vec} {d : Fin 3 → Vec}
    {l a : Ray R} {k t : Fin 3} {b g : Bool} (ax : PanelAxes s x d)
    (hc : ∀ y, c.coord y k = if b = g then y t - l t else 1 - (y t - l t))
    (above : Bool) (hd : d 2 = down t (if above then g else !g))
    (cell : AtCell (toSeed s c) a) (height : a 2 = if above then 0 else -1)
    {j : Fin 3} {e : Bool} {w : Ray R} (onPlane : w 2 = 0)
    (face : FaceInterior (toSeed s c) j e w) : j = k ∧ e = b := by
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  let z : Ray R := fun i => a i + 1
  have low := reach_bounds ((cell.1 a).mpr (fun _ => by grind)) k b
  have high := reach_bounds ((cell.1 z).mpr (fun _ => by unfold z; grind)) k b
  have dw := vertical_delta ax hc above hd w a
  have dz := vertical_delta ax hc above hd w z
  have top : z 2 = a 2 + 1 := rfl
  have endpt : reach (toSeed s c) k b w = 1 := by cases above <;> grind
  unfold reach at endpt
  have eq : j = k := by
    apply Classical.byContradiction
    intro ne
    have h := face.2 k (Ne.symm ne)
    split at endpt <;> grind
  subst j
  have h := face.1
  exact ⟨rfl,by cases e <;> cases b <;> grind⟩

end Chair.Spatial
