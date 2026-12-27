import Chair.ParentDefs
import Chair.CoreParity
import Chair.Grouping

/-!
# Descending a translation of the centers (§5)

The occupied centers alone detect axial pairs, hence the outer tiles
and the cores. This makes it possible to descend a period without first
tracking the orientation or the marks of the translated tiles.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {a v w : Vec}

theorem GridTiling.some_group (t : GridTiling rotations binaryBetween T) :
    ∃ c, GroupAt T c := by
  obtain ⟨p,hp,_⟩ := t.cover ones (by unfold Site; decide)
  obtain ⟨c,hc,_⟩ := t.unique_group hp
  exact ⟨c,hc⟩

theorem GridTiling.outer_parity (t : GridTiling rotations binaryBetween T)
    (x y : Vec) (hx : OuterAt T x) (hy : OuterAt T y) : SameParity x y :=
  (t.outer_class hx y).mp hy

/-- Choose the origin of the next grid at any one of the group centers. -/
theorem GridTiling.common_parity (t : GridTiling rotations binaryBetween T) :
    ∃ a, ∀ c, GroupAt T c → SameParity a c.d := by
  obtain ⟨c,g⟩ := t.some_group
  exact ⟨c.d,fun _ h => group_parity t t.outer_parity g h⟩

theorem GridTiling.halve_period (t : GridTiling rotations binaryBetween T)
    (h : ∀ x, HasCenter T x ↔ HasCenter T (add x v)) : ∃ w, v = twice w := by
  obtain ⟨_,g⟩ := t.some_group
  have e := center_period_even t.outer_parity (group_outer_exists t g) h
  unfold Multiple at e
  refine ⟨⟨v.x / 2, v.y / 2, v.z / 2⟩,?_⟩
  cases v
  simp only [twice,add,Vec.mk.injEq] at e ⊢
  omega

theorem outer_period (h : ∀ x, HasCenter T x ↔ HasCenter T (add x v)) (x : Vec) :
    OuterAt T x ↔ OuterAt T (add x v) := by
  refine ⟨fun ho => ho.translate (fun y => (h y).mp),?_⟩
  rintro ⟨hx,d,hd,hy⟩
  refine ⟨(h x).mpr hx,d,hd,(h _).mpr ?_⟩
  rw [show add (add x d) v = add (add x v) d by simp only [add,Vec.mk.injEq]; omega]
  exact hy

theorem GridTiling.parent_center (t : GridTiling rotations binaryBetween T)
    (a x : Vec) :
    HasCenter (Parent T a) x ↔ HasCenter T (add a (twice x)) ∧
      ¬ OuterAt T (add a (twice x)) := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨_,hp.1,rfl⟩,(t.group_iff hp.1).mp hp⟩
  · rintro ⟨⟨⟨r,d⟩,hc,he⟩,ho⟩
    change d = _ at he
    subst d
    exact ⟨⟨r,x⟩,(t.group_iff hc).mpr ho,rfl⟩

theorem GridTiling.parent_period (t : GridTiling rotations binaryBetween T) (a : Vec)
    (h : ∀ x, HasCenter T x ↔ HasCenter T (add x (twice w))) (x : Vec) :
    HasCenter (Parent T a) x ↔ HasCenter (Parent T a) (add x w) := by
  rw [t.parent_center, t.parent_center,
      show add a (twice (add x w)) = add (add a (twice x)) (twice w) by
        simp only [twice,add,Vec.mk.injEq]; omega]
  exact and_congr (h _) (not_congr (outer_period h _))

end Chair.Census
