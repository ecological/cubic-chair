import Chair.SeedDefs
import Chair.Parity
import Chair.FrameChoice

/-!
# From adjacent hands to a common hand (§5)

Work at doubled cell centers. A property transmitted between chairs
across every shared face propagates by the six axial steps, including
steps for which both sites have the same owner. Every odd lattice site
is reachable, so every tile inherits the property.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

private theorem occupied_site {p : Pose} (hp : p.h ∈ allFrames) :
    ∃ x ∈ cells p, Site x := by
  have h : cell p ⟨-1,-1,-1⟩ ∈ cells p :=
    List.mem_map.mpr ⟨_,by decide +kernel,rfl⟩
  exact ⟨_,h,site_of_mem (proper_frame hp) ((proper_cells p).mem_iff.mpr h)⟩

/-- A predicate closed under face adjacency and true at one chair is
true at every chair of the tiling. -/
theorem GridTiling.propagate_faces {T : Pose → Prop} {rule : Pose → Pose → Bool}
    (t : GridTiling allFrames rule T) {P : Pose → Prop}
    (step : ∀ a, T a → ∀ b, T b → a ≠ b → adjacent a b = true → P a → P b)
    {p q : Pose} (hp : T p) (hq : T q) (start : P p) : P q := by
  let good (x : Vec) := Site x ∧ ∃ a, T a ∧ x ∈ cells a ∧ P a
  have extend : ∀ x, good x → ∀ d ∈ axialSteps, good (add x d) := by
    rintro x ⟨hx,a,ha,xa,hpa⟩ d hd
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
    have hy : Site (add x (twice n)) := by
      simp only [Site,add,twice] at hx ⊢
      omega
    obtain ⟨b,hb,yb⟩ := t.cover _ hy
    refine ⟨hy,b,hb,yb,?_⟩
    by_cases e : a = b
    · exact e ▸ hpa
    · have face : adjacent a b = true := List.any_eq_true.mpr
        ⟨x,xa,List.any_eq_true.mpr ⟨n,hn,List.contains_iff_mem.mpr yb⟩⟩
      exact step a ha b hb e face hpa
  obtain ⟨x,xp,hx⟩ := occupied_site (t.frame _ hp)
  obtain ⟨y,yq,hy⟩ := occupied_site (t.frame _ hq)
  have same : SameParity x y := by
    unfold SameParity
    simp only [Site] at hx hy
    omega
  obtain ⟨_,b,hb,yb,hpb⟩ := axial_closure extend ⟨hx,p,hp,xp,start⟩ same
  have e : b = q := Classical.byContradiction (fun ne => t.separate b hb q hq ne y yb yq)
  exact e ▸ hpb

theorem GridTiling.propagate_hand {T : Pose → Prop} (t : GridTiling allFrames fullBetween T)
    (step : ∀ p, T p → ∀ q, T q → p ≠ q → adjacent p q = true →
      determinant p.h = determinant q.h)
    {p q : Pose} (hp : T p) (hq : T q) : determinant p.h = determinant q.h :=
  t.propagate_faces (P := fun b => determinant p.h = determinant b.h)
    (fun a ha b hb ne h e => e.trans (step a ha b hb ne h)) hp hq rfl

end Chair.Census
