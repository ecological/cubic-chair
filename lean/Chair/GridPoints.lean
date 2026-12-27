import Chair.SpaceDefs
import Chair.PartialGrid

/-!
# From doubled cell centers to unit grid cubes (§16)

The discrete sites are odd triples. Their lower corners are obtained by
integer floor division before casting into the ordered field, including
for negative cell coordinates. One axial step of a site therefore moves
the corresponding lower corner by exactly one unit.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels

universe u
variable {R : Type u} [Field R]
attribute [local instance] Lean.Grind.Ring.intCast

def component (v : Vec) (i : Fin 3) : Int :=
  if i = 0 then v.x else if i = 1 then v.y else v.z

def lower (R : Type u) [Field R] (x : Vec) : Ray R :=
  fun i => ((component x i / 2 : Int) : R)

def axial (i : Fin 3) : Vec :=
  ⟨if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0⟩

theorem axial_normal (i : Fin 3) : axial i ∈ normals :=
  (show ∀ k, axial k ∈ normals by decide +kernel) i

theorem site_plus (x : Vec) (hx : Site x) (i : Fin 3) : Site (add x (twice (axial i))) := by
  simp only [Site,add,twice] at hx ⊢
  omega

theorem site_minus (x : Vec) (hx : Site x) (i : Fin 3) : Site (sub x (twice (axial i))) := by
  simp only [Site,sub,add,twice] at hx ⊢
  omega

private theorem step (i j : Fin 3) :
    component (twice (axial i)) j = if j = i then 2 else 0 :=
  (show ∀ a b : Fin 3, component (twice (axial a)) b = if b = a then 2 else 0
    by decide +kernel) i j

theorem lower_plus (x : Vec) (i j : Fin 3) :
    lower R (add x (twice (axial i))) j = if j = i then lower R x j + 1 else lower R x j := by
  have h (a b : Vec) : component (add a b) j = component a j + component b j := by
    simp only [component,add]
    split <;> first | rfl | split <;> rfl
  simp only [lower,h,step]
  split
  · rw [show (component x j + 2) / 2 = component x j / 2 + 1 by omega,
      Ring.intCast_add,Ring.intCast_one]
  · rw [Int.add_zero]

theorem lower_minus (x : Vec) (i j : Fin 3) :
    lower R (sub x (twice (axial i))) j = if j = i then lower R x j - 1 else lower R x j := by
  have h (a b : Vec) : component (sub a b) j = component a j - component b j := by
    simp only [component,sub]
    split <;> first | rfl | split <;> rfl
  simp only [lower,h,step]
  split
  · rw [show (component x j - 2) / 2 = component x j / 2 - 1 by omega,
      Ring.intCast_sub,Ring.intCast_one]
  · rw [Int.sub_zero]

theorem lower_onto (v : Ray R) (hv : ∀ i, ∃ n : Int, v i = (n : R)) :
    ∃ x, Site x ∧ lower R x = v := by
  let z := fun i => Classical.choose (hv i)
  let x : Vec := ⟨2*z 0+1,2*z 1+1,2*z 2+1⟩
  refine ⟨x,by simp only [Site,x]; omega,?_⟩
  funext i
  have e : component x i / 2 = z i := by
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;>
      simp [component,x] <;> omega
  rw [lower,e]
  exact (Classical.choose_spec (hv i)).symm

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem lower_injective {x y : Vec} (hx : Site x) (hy : Site y) (e : lower R x = lower R y) :
    x = y := by
  have eq (i : Fin 3) : component x i / 2 = component y i / 2 :=
    le_antisymm (OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (le_of_eq (congrFun e i)))
      (OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (le_of_eq (congrFun e.symm i)))
  have a : x.x / 2 = y.x / 2 := eq 0
  have b : x.y / 2 = y.y / 2 := eq 1
  have c : x.z / 2 = y.z / 2 := eq 2
  cases x
  cases y
  simp only [Site,Vec.mk.injEq] at hx hy a b c ⊢
  omega

end Chair.Spatial
