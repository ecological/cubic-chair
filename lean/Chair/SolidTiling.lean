import Chair.SolidSpace
import Chair.OpenBox
import Chair.ShortMoves

/-!
# Tiling by the closed chair solids

The ordinary covering and disjoint-interior conditions are equivalent
to the corresponding conditions on the seven labeled pieces. For the
reverse direction, start with a piece containing a common point. Move
into its interior within the second solid, then into the interior of
a piece of the second solid while staying inside the first piece.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

structure SolidTiling (H : Cube R → Prop) : Prop where
  cover : ∀ x, ∃ a, H a ∧ Solid a x
  disjoint : ∀ a, H a → ∀ b, H b → a ≠ b → ∀ x, Near (Solid a) x → ¬ Near (Solid b) x

private theorem piece_unique {a : Cube R} {x : Ray R} {v w : Vec} (hv : v ∈ V) (hw : w ∈ V)
    (h : (part a v).inside x) (k : (part a w).inside x) : v = w := by
  have signs : ∀ u ∈ V, ∀ z ∈ V,
      (∀ i, component u i = -1 ↔ component z i = -1) → u = z := by
    decide +kernel
  apply signs _ hv _ hw
  intro i
  have left := h i
  have right := k i
  simp only [part,Cube.coord] at left right
  grind

private theorem near_solid {a : Cube R} {x : Ray R} {v : Vec} (hv : v ∈ V)
    (inside : (part a v).inside x) : Near (Solid a) x := by
  obtain ⟨l,h,mid,sub⟩ := inside_near inside
  refine ⟨l,h,mid,fun y hy => ⟨v,hv,?_⟩⟩
  intro i
  exact ⟨le_of_lt (sub y hy i).1,le_of_lt (sub y hy i).2⟩

/-- Even a boundary point of one chair cannot lie in the interior
of a different chair. -/
theorem Separated.solid_disjoint {H : Cube R → Prop} (sep : Separated H)
    {a b : Cube R} (ha : H a) (hb : H b) (ne : a ≠ b)
    {x : Ray R} (hit : Solid a x) : ¬ Near (Solid b) x := by
  obtain ⟨v,hv,xv⟩ := hit
  rintro ⟨_,_,mid,sub⟩
  obtain ⟨y,yv,box⟩ := inside_in_box _ xv mid
  obtain ⟨w,hw,yw⟩ := sub y box
  obtain ⟨_,_,center,stay⟩ := inside_near yv
  obtain ⟨z,zw,both⟩ := inside_in_box _ yw center
  exact ne (sep a ha b hb v hv w hw z (stay z both) zw).1

theorem solid_tiling_iff {H : Cube R → Prop} :
    SolidTiling H ↔ Separated H ∧ CoversSpace (Parts H) := by
  constructor
  · intro t
    constructor
    · intro a ha b hb v hv w hw x hx hy
      by_cases eq : a = b
      · subst b
        exact ⟨rfl,piece_unique hv hw hx hy⟩
      exact (t.disjoint a ha b hb eq x (near_solid hv hx) (near_solid hw hy)).elim
    · intro x
      obtain ⟨a,ha,v,hv,hit⟩ := t.cover x
      exact ⟨_,⟨a,ha,v,hv,rfl⟩,hit⟩
  · rintro ⟨sep,cover⟩
    constructor
    · intro x
      obtain ⟨_,⟨a,ha,v,hv,rfl⟩,hit⟩ := cover x
      exact ⟨a,ha,v,hv,hit⟩
    · rintro a ha b hb ne x ⟨_,_,mid,sub⟩
      exact sep.solid_disjoint ha hb ne (sub x mid)

end Chair.Spatial
