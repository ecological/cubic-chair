import Chair.GroupGeometry
import Chair.Parity

/-!
# Parity of the group centers (§5)

A fixed noncentral child witnesses an outer center at an odd offset in
every coordinate. Thus the common parity of the outer centers determines
the parity of all group centers. The axial criterion also detects their
spacing from the occupied centers alone.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop}

private def firstChild : Pose := ⟨identity,⟨-1,-1,-1⟩⟩

private theorem odd_offset : ∀ r ∈ rotations, Site (act r firstChild.d) := by
  unfold Site
  decide +kernel

theorem GroupAt.outer_offset (t : GridTiling rotations binaryBetween T)
    {c : Pose} (g : GroupAt T c) : ∃ d, Site d ∧ OuterAt T (add c.d d) := by
  have hc := t.frame c g.1
  have odd := odd_offset c.h hc
  have child : Child c (composePose c firstChild) := ⟨_,by decide,rfl⟩
  have ne : composePose c firstChild ≠ c := by
    intro e
    have x := congrArg (fun p : Pose => p.d.x) e
    change c.d.x + (act c.h firstChild.d).x = c.d.x at x
    have := odd.1
    omega
  exact ⟨_,odd,(g.child_outer hc child ne).1⟩

theorem group_outer_exists (t : GridTiling rotations binaryBetween T)
    {c : Pose} (g : GroupAt T c) : ∃ a, OuterAt T a := by
  obtain ⟨_,_,ho⟩ := g.outer_offset t
  exact ⟨_,ho⟩

theorem group_parity (t : GridTiling rotations binaryBetween T)
    (par : ∀ a b, OuterAt T a → OuterAt T b → SameParity a b)
    {c d : Pose} (g : GroupAt T c) (h : GroupAt T d) : SameParity c.d d.d := by
  obtain ⟨u,hu,hcu⟩ := g.outer_offset t
  obtain ⟨v,hv,hdv⟩ := h.outer_offset t
  have eq := par _ _ hcu hdv
  simp only [SameParity,Site,add] at hu hv eq ⊢
  omega

/-- Even one-way preservation of occupied centers preserves axial pairs. -/
theorem OuterAt.translate {a v : Vec} (ho : OuterAt T a)
    (shift : ∀ x, HasCenter T x → HasCenter T (add x v)) : OuterAt T (add a v) := by
  obtain ⟨ha,d,hd,hn⟩ := ho
  refine ⟨shift a ha,d,hd,?_⟩
  rw [show add (add a v) d = add (add a d) v by simp only [add, Vec.mk.injEq]; omega]
  exact shift _ hn

/-- A period of the center set is divisible by two in all three coordinates. -/
theorem center_period_even
    (par : ∀ a b, OuterAt T a → OuterAt T b → SameParity a b)
    (nonempty : ∃ a, OuterAt T a) {v : Vec}
    (period : ∀ x, HasCenter T x ↔ HasCenter T (add x v)) : Multiple 2 v := by
  obtain ⟨a,ho⟩ := nonempty
  have eq := par _ _ ho (ho.translate fun x => (period x).mp)
  simp only [SameParity,add] at eq
  unfold Multiple
  omega

end Chair.Census
