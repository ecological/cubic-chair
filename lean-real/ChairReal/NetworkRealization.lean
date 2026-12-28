import ChairReal.NetworkTransfers
import ChairReal.GroupBridge
import Chair.Existence

/-!
# From unit-cell ownership to Euclidean tilings and left factorizations

The coordinate convention in the network argument uses doubled cube
centers. Lattice elements act on integral lower corners, with the common
half-unit shift restored by the associated isometry.
-/
noncomputable section
namespace Chair.Network
open Chair.Dissection Chair.Census Chair.Rotations Chair.Lattice
open Chair.Spatial.RealSpace Set

variable {q : ℕ} {d : Fin q → Vec} {T : Fin q → Pose → Prop}

private def correction (r : Vec) : Vec :=
  let v := sub (act r ones) ones
  ⟨v.x / 2,v.y / 2,v.z / 2⟩

private theorem correction_eq : ∀ h ∈ rotations,
    add (twice (correction h)) ones = act h ones := by decide +kernel

def latticePose (q : ℕ) (d : Vec) (p : Pose) (h : p.h ∈ rotations) : Γ :=
  (add (scale (6*q) (add d (scale q p.d)))
    (add (scale (3*(q:ℤ)^2) ones) (correction p.h)),
   ⟨p.h,(mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp h))⟩)

theorem physical_eq (q : ℕ) (d : Vec) (p : Pose) (hp : p.h ∈ rotations) (v : Vec) :
    physical q d p v = dbl (point (latticePose q d p hp) v) := by
  simp only [physical,dbl,twice,act_add,point,latticePose,nodeCenter]
  rw [← correction_eq _ hp]
  simp only [twice,add,scale,Vec.mk.injEq]
  constructor
  · ring
  constructor <;> ring

def placements (d : Fin q → Vec) (T : Fin q → Pose → Prop) : Set Γ :=
  {g | ∃ i p, T i p ∧ ∃ hp : p.h ∈ rotations, g = latticePose q (d i) p hp}

theorem placements_proper {g : Γ} (hg : g ∈ placements d T) : Proper (motion g) := by
  obtain ⟨_,p,_,hp,rfl⟩ := hg
  exact (proper_conjugate _ _).mpr ((proper_grid (rigid_coords _)).mpr
    ((mem_rotations_iff _).mp hp))

theorem realize_partition (A : Finset Vec) (t : ∀ i, GridTiling rotations binaryBetween (T i))
    (own : ∀ x, ∃! a : Fin q × Pose, T a.1 a.2 ∧ Owns q (d a.1) a.2 A x) :
    LeftTiles (tileSet ↑A) (placements d T) ∧
      Tiles (solid ↑A) (motion '' placements d T) := by
  suffices h : LeftTiles (tileSet ↑A) (placements d T) from
    ⟨h,(geometric_iff _ _).mp h⟩
  apply (partition_iff _ _).mpr
  intro x
  obtain ⟨⟨i,p⟩,⟨hp,v,m,e⟩,uniq⟩ := own x
  have r := (t i).frame p hp
  refine ⟨latticePose q (d i) p r,⟨⟨i,p,hp,r,rfl⟩,v,m,?_⟩,?_⟩
  · exact dbl_inj ((physical_eq _ _ _ r v).symm.trans e)
  · rintro _ ⟨⟨j,s,hs,u,rfl⟩,w,n,a⟩
    have eq : (j,s) = (i,p) := uniq (j,s)
      ⟨hs,w,n,(physical_eq _ _ _ u w).trans (congrArg dbl a)⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl


variable [NeZero q]

/-- Every admissible choice of offsets and every independent choice of
registered binary chair tilings gives a tiling of the actual solid. -/
theorem realize_networks (hq : 1 < q) (cop : q.Coprime 210)
    (hd : Offsets.Projects d) (t : ∀ i, GridTiling rotations binaryBetween (T i)) :
    LeftTiles (tileSet ↑(chair q)) (placements d T) ∧
    Tiles (solid ↑(chair q)) (motion '' placements d T) ∧
    ∀ f ∈ motion '' placements d T, Proper f := by
  obtain ⟨g,r⟩ := realize_partition (chair q) t (chair_partition hq cop hd t)
  refine ⟨g,r,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact placements_proper ha

/-- The construction and existence assertions for the family, including
the existence part of Corollary 1. -/
theorem theoremA_construction (hq : 1 < q) (cop : q.Coprime 210) :
    (chair q).card = 1512 * q^5 ∧ (tileSet ↑(chair q)).Finite ∧
    ∃ S, LeftTiles (tileSet ↑(chair q)) S ∧ Tiles (solid ↑(chair q)) (motion '' S) ∧
      ∀ f ∈ motion '' S, Proper f :=
  ⟨chair_count hq cop,finite_tile (Finset.finite_toSet _),_,
    realize_networks (T := fun _ => limitTiling) hq cop
      (Offsets.direction_projects cop) (fun _ => seed_tiling.1)⟩

theorem corollaryOne_of_asymmetry (hq : 1 < q) (cop : q.Coprime 210)
    (asym : ∀ F, Tiles (solid ↑(chair q)) F → Asymmetric (solid ↑(chair q)) F) :
    (tileSet ↑(chair q)).Finite ∧ (∃ S, LeftTiles (tileSet ↑(chair q)) S) ∧
    ∀ S, LeftTiles (tileSet ↑(chair q)) S → ∀ g : Γ, (fun t => g*t) '' S = S → g = 1 := by
  obtain ⟨_,f,S,t,_⟩ := theoremA_construction hq cop
  exact ⟨f,⟨S,t⟩,fun _ h _ e => stabilizer_trivial h asym e⟩

end Chair.Network
