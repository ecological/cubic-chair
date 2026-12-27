import Chair.PlacedChair

/-! # Relating signed local offsets to integer lower corners -/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels
attribute [local instance] Lean.Grind.Ring.intCast

private theorem at_sign (v : Vec) (hv : v ∈ V) (i : Fin 3) :
    component v i = -1 ∨ component v i = 1 :=
  (show ∀ w ∈ V, ∀ j, component w j = -1 ∨ component w j = 1 by decide +kernel) v hv i

private theorem cell_term (p : Pose) (v : Vec) (j : Fin 3) :
    component (cell p v) j = 2 * component p.d j + component (act p.h v) j := by
  unfold component
  simp only [cell,twice,add]
  split <;> first | omega | split <;> omega

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem lower_oriented {p : Pose} {v : Vec} (hv : v ∈ V) (i j : Fin 3) (f : Bool)
    (e : component (act p.h v) j = if f then -component v i else component v i) :
    lower R (cell p v) j = (component p.d j : R) -
      (if f then (1 - (if component v i = -1 then 1 else 0))
       else (if component v i = -1 then 1 else 0)) := by
  have a (n : Int) : (2 * n + 1) / 2 = n := by omega
  have b (n : Int) : (2 * n + -1) / 2 = n - 1 := by omega
  unfold lower
  rw [cell_term,e]
  cases f <;> rcases at_sign v hv i with h|h <;>
    simp [h,a,b,Ring.intCast_sub,Ring.intCast_one] <;> grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem transport_part {a : Cube R} {p : Pose} {v w : Vec} (hv : v ∈ V) (hw : w ∈ V)
    (i j : Fin 3) (f : Bool)
    (ev : component (act p.h v) j = if f then -component v i else component v i)
    (ew : component (act p.h w) j = if f then -component w i else component w i)
    (x : Ray R)
    (h : (part a v).coord x i = if f then 1 - (x j - lower R (cell p v) j)
      else x j - lower R (cell p v) j) :
    (part a w).coord x i = if f then 1 - (x j - lower R (cell p w) j)
      else x j - lower R (cell p w) j := by
  rw [lower_oriented (p := p) hv i j f ev] at h
  rw [lower_oriented (p := p) hw i j f ew]
  simp only [Cube.coord,part] at h ⊢
  cases f <;> grind

end Chair.Spatial
