import Chair.Porous
import Chair.OneCube

/-!
# The porous packing admits no spatial completion

A chair has a cell with three distinct face neighbors in that chair.
A vacancy of the porous packing has only two vacant face neighbors.
Consequently no further registered chair can be inserted. On the other
hand, a spatial completion would force a registered chair into a vacancy
by the corner rule, even if the added chairs could have arbitrary frames.
-/

namespace Chair.Census.Porous
open Chair.Dissection Chair.Panels Chair.Rotations

private theorem rotate_normal : ∀ r ∈ rotations, ∀ n ∈ normals, act r n ∈ normals := by
  rw [catalogue_correct.1]
  decide +kernel

/-- Every proper grid pose meets an occupied site. -/
theorem saturated {p : Pose} (hp : p.h ∈ rotations) :
    ∃ x ∈ cells p, Occupied tiles x := by
  let v : Vec := ⟨-1,-1,-1⟩
  have hv : cell p v ∈ cells p := List.mem_map.mpr ⟨v,by decide,rfl⟩
  apply Classical.byContradiction
  intro miss
  have vacant {x} (hx : x ∈ cells p) : ¬ Occupied tiles x :=
    fun h => miss ⟨x,hx,h⟩
  obtain ⟨a,_,b,_,_,gap⟩ := (every_hole (site_of_mem hp hv) (vacant hv)).1
  have edge (n : Vec) (hn : n ∈ normals) (hnv : add v (twice n) ∈ V) :
      act p.h n = a ∨ act p.h n = b := by
    apply (gap _ (rotate_normal _ hp _ hn)).mp
    apply vacant
    refine List.mem_map.mpr ⟨_,hnv,?_⟩
    simp only [cell,twice,act_add]
    simp only [add,Vec.mk.injEq]
    omega
  have ex := edge ⟨1,0,0⟩ (by decide) (by decide)
  have ey := edge ⟨0,1,0⟩ (by decide) (by decide)
  have ez := edge ⟨0,0,1⟩ (by decide) (by decide)
  have xy : act p.h ⟨1,0,0⟩ ≠ act p.h ⟨0,1,0⟩ :=
    fun e => (by decide : (⟨1,0,0⟩ : Vec) ≠ ⟨0,1,0⟩) (act_inj hp e)
  have xz : act p.h ⟨1,0,0⟩ ≠ act p.h ⟨0,0,1⟩ :=
    fun e => (by decide : (⟨1,0,0⟩ : Vec) ≠ ⟨0,0,1⟩) (act_inj hp e)
  have yz : act p.h ⟨0,1,0⟩ ≠ act p.h ⟨0,0,1⟩ :=
    fun e => (by decide : (⟨0,1,0⟩ : Vec) ≠ ⟨0,0,1⟩) (act_inj hp e)
  grind

/-- Even without any matching condition, the packing is maximal among
separated families of proper grid poses. -/
theorem maximal {T : Pose → Prop} (incl : ∀ p, tiles p → T p)
    (frame : ∀ p, T p → p.h ∈ rotations)
    (sep : ∀ p, T p → ∀ q, T q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q) :
    T = tiles := by
  funext p
  refine propext ⟨fun hp => ?_,incl p⟩
  obtain ⟨x,hx,q,hq,hy⟩ := saturated (frame _ hp)
  have eq : p = q := Classical.byContradiction fun ne =>
    sep _ hp _ (incl _ hq) ne x hx hy
  exact eq.symm ▸ hq

end Chair.Census.Porous

namespace Chair.Spatial
open Lean.Grind Std Chair.Census

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- No spatial tiling can contain the registered porous packing, regardless
of colors or the orientations of the other chairs. -/
theorem porous_no_completion {H : Cube R → Prop} (sep : Separated H)
    (cover : CoversSpace (Parts H)) :
    ¬ (∀ p, Porous.tiles p → Registered H p) := by
  intro incl
  have eq := Porous.maximal incl (by
    rintro _ ⟨_,_,_,h,rfl⟩
    exact proper_frame h.1) (registered_sep sep)
  have corner := registered_corner sep cover
  rw [eq] at corner
  exact Porous.missing.2 (corner _ Porous.missing.1
    (Porous.every_hole Porous.missing.1 Porous.missing.2).2)

end Chair.Spatial
