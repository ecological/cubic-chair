import ChairReal.NetworkLinks
import ChairReal.BallCavity

/-!
# Socket forcing in an arbitrary real tiling of the edited network chair

Fix one coordinate grid, with no assumptions about which copies respect
it. If a socket lies on this grid, three of its walls suffice to force an
entire grid copy over its bottom cell. The lattice group acts on lower
corners by a conjugated motion. Its half-unit shift is accounted for when
using the corner theorem on ordinary doubled cell centers.
-/

noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Panels Chair.Census Chair.Rotations Set
open Chair.Spatial hiding chart
open Chair.Spatial.RealSpace Chair.Orthant
open Chair.BallSteps (Cell)
open Chair.BallTopology (index occupiedCell three_neighbors)

/-- The part of a real family that is registered on the current unit grid. -/
def chart (F : Family) : Set Γ := {g | motion g ∈ F}

namespace Cavity

variable {F : Family} {A : Finset Vec}

private def corner (v : Vec) : Cell := ⟨v.x,v.y,v.z⟩

private def cornersOf (A : Finset Vec) : List Cell := A.toList.map corner

private theorem cube_eq (v : Vec) : BallTopology.cube (corner v) = voxel v := by
  have e (i : Fin 3) : BallTopology.coord (corner v) i = component v i := by
    fin_cases i <;> rfl
  ext x
  simp only [BallTopology.cube,BallTopology.segment,voxel,gridPoint,mem_setOf_eq,e]

private theorem solid_eq (A : Finset Vec) :
    BallTopology.solid (cornersOf A) = solid ↑A := by
  ext x
  constructor
  · rintro ⟨c,hc,hit⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    exact ⟨v,Finset.mem_toList.mp hv,by rwa [← cube_eq]⟩
  · rintro ⟨v,hv,hit⟩
    exact ⟨_,List.mem_map.mpr ⟨v,Finset.mem_toList.mpr hv,rfl⟩,by rwa [cube_eq]⟩

private theorem as_cells (h : Tiles (solid ↑A) F) :
    BallTopology.tiles (cornersOf A) F := by
  unfold BallTopology.tiles
  rw [solid_eq]
  exact h

private theorem corner_index (v : Vec) : index (corner v) = dbl v := by
  simp only [index,corner,dbl,twice,add,ones,Vec.mk.injEq]
  omega

/-- Negative axes shift the lower corner by an extra unit. -/
private def corr (r : Vec) : Vec :=
  let z := sub (act r ones) ones
  ⟨z.x/2,z.y/2,z.z/2⟩

private theorem corr_eq : ∀ r ∈ allFrames, dbl (corr r) = act r ones := by
  decide +kernel

def direct (g : Γ) : Pose := ⟨g.2.val,sub g.1 (corr g.2.val)⟩

theorem direct_onto {p : Pose} (hp : p.h ∈ allFrames) :
    ∃ g : Γ, direct g = p := by
  refine ⟨(add p.d (corr p.h),⟨p.h,hp⟩),?_⟩
  simp [direct,sub,add]

private theorem cell_eq (g : Γ) (v : Vec) :
    cell (direct g) (dbl v) = dbl (point g v) := by
  simp only [cell,direct,point,dbl,twice,act_add]
  rw [← corr_eq _ g.2.property]
  simp only [dbl,twice,add,sub,Vec.mk.injEq]
  omega

private theorem corr_component (g : Γ) (i : Fin 3) :
    2 * component (corr g.2.val) (poseAxis g.2.val i) + 1 =
      if poseFlip g.2.val i then -1 else 1 := by
  have e (x : Vec) (j : Fin 3) : component (dbl x) j = 2 * component x j + 1 := by
    fin_cases j <;> simp [dbl,twice,add,ones,component] <;> omega
  rw [← e,corr_eq _ g.2.property,signedCoord g.2.property]
  rw [show component ones i = 1 by fin_cases i <;> rfl]

theorem direct_coords (g : Γ) : inCoords (motion g) = gridMotion (direct g) := by
  funext x j
  obtain ⟨i,rfl⟩ := (signedRows _ g.2.property).1 j
  obtain ⟨z,hz⟩ := halfShift.surjective (euclid x)
  obtain ⟨u,rfl⟩ := euclid.surjective z
  have ex : x i = u i + 1/2 := congrArg (fun y : E3 => y i) hz.symm
  rw [inCoords,← hz,motion,conjugate_apply]
  change inCoords (rigid g) u (poseAxis (pose g).h i) + 1/2 =
    gridMotion (direct g) x (poseAxis (direct g).h i)
  rw [rigid_coords,motionCoord (pose_signed g),motionCoord (g := direct g) g.2.property,ex]
  have cs (v w : Vec) (k : Fin 3) : component (sub v w) k = component v k - component w k := by
    fin_cases k <;> rfl
  have h := congrArg (Int.cast (R := ℝ)) (corr_component g i)
  simp only [pose,direct,gridPoint,cs,Int.cast_sub]
  by_cases a : poseFlip g.2.val i = true
  · simp [a] at h ⊢
    linarith
  · simp [a] at h
    simp [a,h,add_assoc]

private theorem occupied (x : Vec) :
    occupiedCell (cornersOf A) F (dbl x) ↔
      ∃ g ∈ chart F, ∃ v ∈ A, point g v = x := by
  constructor
  · rintro ⟨p,⟨hp,f,hf,ef⟩,c,hc,e⟩
    obtain ⟨g,rfl⟩ := direct_onto hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    rw [corner_index,cell_eq] at e
    have eq : motion g = f := inCoords_injective ((direct_coords g).trans ef.symm)
    exact ⟨g,show motion g ∈ F by rwa [eq],v,Finset.mem_toList.mp hv,dbl_inj e⟩
  · rintro ⟨g,hg,v,hv,rfl⟩
    exact ⟨direct g,⟨g.2.property,motion g,hg,direct_coords g⟩,corner v,
      List.mem_map.mpr ⟨_,Finset.mem_toList.mpr hv,rfl⟩,by rw [corner_index,cell_eq]⟩

/-- A general form of the corner theorem for finite lattice solids. The
unregistered copies still participate in the Euclidean covering. -/
theorem three_walls (t : Tiles (solid ↑A) F) (x : Vec)
    (walls : ∀ n ∈ normals,
      (∃ g ∈ chart F, ∃ v ∈ A, point g v = add x n) ∨
      (∃ g ∈ chart F, ∃ v ∈ A, point g v = sub x n)) :
    ∃ g ∈ chart F, ∃ v ∈ A, point g v = x := by
  apply (occupied x).mp
  apply three_neighbors (as_cells t) _ (by simp only [Site,dbl,twice,add,ones]; omega)
  intro n hn
  have addEq : add (dbl x) (twice n) = dbl (add x n) := by
    simp only [dbl,add,twice,Vec.mk.injEq]
    omega
  have subEq : sub (dbl x) (twice n) = dbl (sub x n) := by
    simp only [dbl,sub,add,twice,Vec.mk.injEq]
    omega
  rw [addEq,subEq,occupied,occupied]
  exact walls _ hn

theorem chart_separation (t : Tiles (solid ↑A) F) {g h : Γ} (hg : g ∈ chart F)
    (hh : h ∈ chart F) {x y : Vec} (hx : x ∈ A) (hy : y ∈ A) (eq : point g x = point h y) :
    g = h := by
  apply motion_injective
  by_contra ne
  have dis := t.2 (motion g) hg (motion h) hh ne
  rw [solid_move,solid_move] at dis
  exact Set.disjoint_left.mp dis
    (center_interior.mpr ⟨x,hx,rfl⟩) (center_interior.mpr ⟨y,hy,eq.symm⟩)

private theorem normal_preimage (g : Γ) {n : Vec} (hn : n ∈ normals) :
    ∃ m ∈ normals, act g.2.val m = n :=
  (show ∀ r ∈ allFrames, ∀ n ∈ normals, ∃ m ∈ normals, act r m = n
    by decide +kernel) _ g.2.property _ hn

/-- Place the five intact walls using the receiver's signed frame.
At least one of the two neighbors is available on each axis. -/
theorem bottom {q : ℕ} [NeZero q] (hq : 1 < q) (cop : q.Coprime 210)
    (t : Tiles (solid ↑(chair q)) F) (g : Γ) (hg : g ∈ chart F)
    (a : Transfer) (ha : a ∈ tips) :
    ∃ h ∈ chart F, ∃ y ∈ chair q, point h y = point g (atPort q (a.code false)) := by
  apply three_walls t
  intro n hn
  obtain ⟨m,hm,e⟩ := normal_preimage g hn
  have walls := (socket_faces hq cop ha).2
  by_cases ne : m = a.n
  · obtain ⟨opp,diff⟩ := (show ∀ u ∈ normals, sub zero u ∈ normals ∧ sub zero u ≠ u
      by decide +kernel) m hm
    right
    refine ⟨g,hg,_,walls _ opp (ne ▸ diff),?_⟩
    simp only [point,act_add,act_sub,act_zero,e]
    simp only [add,sub,zero,Vec.mk.injEq]
    omega
  · left
    refine ⟨g,hg,_,walls _ hm ne,?_⟩
    simp only [point,act_add,e]
    simp only [add,add_assoc]

end Cavity

/-- Every grid copy has a reciprocal, grid-aligned partner at every
port, even if the original tiling also contains off-grid copies. -/
theorem chart_links {q : ℕ} [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) {F : Family}
    (h : Tiles (solid ↑(chair q)) F) : NodeSep q (chart F) ∧ Links q (chart F) := by
  have dis : DisjointCopies q (chart F) :=
    fun _ hg _ hx _ hk _ hy eq => Cavity.chart_separation h hg hk hx hy eq
  have sep := separated hq cop dis
  exact ⟨sep,reciprocal sep (forced hq cop dis (Cavity.bottom hq cop h))⟩

end Chair.Network
