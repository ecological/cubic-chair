import Chair.RealizePose
import Chair.Existence

/-! # A discrete tiling gives a covering by separated spatial chairs -/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels Chair.Rotations Chair.Contacts
attribute [local instance] Lean.Grind.Ring.intCast

private theorem interval_unique (a b : Int) (z : R)
    (u : (a:R) < z ∧ z < (a:R) + 1) (v : (b:R) < z ∧ z < (b:R) + 1) : a = b := by
  have left : a < b + 1 := by
    apply OrderedRing.lt_of_intCast_lt_intCast (R := R)
    rw [Ring.intCast_add,Ring.intCast_one]
    exact lt_trans u.1 v.2
  have right : b < a + 1 := by
    apply OrderedRing.lt_of_intCast_lt_intCast (R := R)
    rw [Ring.intCast_add,Ring.intCast_one]
    exact lt_trans v.1 u.2
  omega

private theorem same_site {a b : Cube R} {p q : Pose} {v w : Vec} {x : Ray R}
    (ap : RepresentsPose a p) (bq : RepresentsPose b q)
    (fp : p.h ∈ rotations) (fq : q.h ∈ rotations) (hv : v ∈ V) (hw : w ∈ V)
    (ha : (part a v).inside x) (hb : (part b w).inside x) : cell p v = cell q w := by
  apply lower_injective (R := R) (site_of_mem fp (List.mem_map.mpr ⟨v,hv,rfl⟩))
    (site_of_mem fq (List.mem_map.mpr ⟨w,hw,rfl⟩))
  funext i
  have eq := interval_unique _ _ (x i) (((ap.2 v hv).2 x).mp ha i) (((bq.2 w hw).2 x).mp hb i)
  simp only [lower,eq]

variable {T : Pose → Prop}

theorem realized_separated (grid : GridTiling rotations binaryBetween T) :
    Separated (Realized R T) := by
  rintro a ⟨p,hp,ap⟩ b ⟨q,hq,bq⟩ v hv w hw x ha hb
  have eq := same_site ap bq (grid.frame p hp) (grid.frame q hq) hv hw ha hb
  have e : p = q := by
    apply Classical.byContradiction
    intro ne
    exact grid.separate p hp q hq ne _ (List.mem_map.mpr ⟨v,hv,rfl⟩) (List.mem_map.mpr ⟨w,hw,eq.symm⟩)
  subst q
  exact ⟨pose_unique ap bq,cell_inj (grid.frame p hp) eq⟩

theorem realized_cover (floor : HasFloor R) (grid : GridTiling rotations binaryBetween T) :
    CoversSpace (Parts (Realized R T)) := by
  apply grid_covers_space floor
  intro x hx
  obtain ⟨p,hp,mem⟩ := grid.cover x hx
  obtain ⟨a,h⟩ := pose_exists R (grid.frame p hp)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,⟨a,⟨p,hp,h⟩,v,hv,rfl⟩,h.2 v hv⟩

end Chair.Spatial
