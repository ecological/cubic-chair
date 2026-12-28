import ChairReal.NetworkPorts
import ChairReal.NetworkAlignment

/-! # The occupied region of one logical network

A network fills its periodic region, including the boundary. The proof
uses the actual moved unit cubes, so disjoint network families can be
compared via their sets of integral lower corners.
-/
noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Rotations Chair.Census Chair.Spatial
open Chair.Spatial.RealSpace Set

variable {q : ℕ} [NeZero q] {S : Set Γ}

def occupiedSet (q : ℕ) [NeZero q] (S : Set Γ) : Set Vec :=
  {x | ∃ g ∈ S, ∃ v ∈ chair q, point g v = x}

def piecesOf (q : ℕ) [NeZero q] (T : Pose → Prop) : Set Γ :=
  {g | ∃ p, T p ∧ ∃ h : p.h ∈ rotations, g = latticePose q zero p h}

private theorem ambient_voxel (q : ℕ) (k b u : Vec) :
    Lattice.voxel (ambient q k b u) = voxel q k b u := by
  ext x
  simp only [Lattice.voxel,voxel,segment,start,Fin.forall_fin_succ,gridPoint,
    component,ambient,add,sub,scale]
  norm_num [show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]

theorem network_region (hq : 1 < q) (cop : q.Coprime 210)
    {T : Pose → Prop} (t : GridTiling rotations binaryBetween T) :
    solid (occupiedSet q (piecesOf q T)) = region q := by
  have mem {k b u : Vec} (hb : b ∈ blocks) (hu : Inside q u) :
      ambient q k b u ∈ occupiedSet q (piecesOf q T) ↔ Occupied q k b u := by
    have h := chair_occupancy hq cop t hb hu zero k
    rw [show sub k zero = k by simp [sub,zero]] at h
    rw [← h]
    constructor
    · rintro ⟨_,⟨p,hp,r,rfl⟩,v,hv,e⟩
      exact ⟨p,hp,v,hv,by rw [physical_eq _ _ _ r,e]⟩
    · rintro ⟨p,hp,v,hv,e⟩
      have r := t.frame p hp
      exact ⟨_,⟨p,hp,r,rfl⟩,v,hv,dbl_inj ((physical_eq _ _ _ r _).symm.trans e)⟩
  ext x
  constructor
  · rintro ⟨v,hv,hx⟩
    obtain ⟨k,b,u,hb,hu,rfl⟩ := ambient_cover (NeZero.pos q) v
    exact ⟨k,b,u,hb,hu,(mem hb hu).mp hv,by rwa [← ambient_voxel]⟩
  · rintro ⟨k,b,u,hb,hu,ho,hx⟩
    exact ⟨_,(mem hb hu).mpr ho,by rwa [ambient_voxel]⟩

theorem occupied_move (q : ℕ) [NeZero q] (g : Γ) (S : Set Γ) :
    solid (occupiedSet q ((fun t => g*t) '' S)) = motion g '' solid (occupiedSet q S) := by
  rw [solid_move]
  apply congrArg solid
  ext x
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,v,hv,rfl⟩
    exact ⟨_,⟨_,ht,_,hv,rfl⟩,(point_mul _ _ _).symm⟩
  · rintro ⟨_,⟨t,ht,v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨_,ht,rfl⟩,_,hv,point_mul _ _ _⟩

theorem regions_tile {ι : Type*} (parts : ι → Set Γ)
    (cell : CellTiles ↑(chair q) S) (covers : ∀ t, t ∈ S ↔ ∃ i, t ∈ parts i)
    (uniq : ∀ i j, ∀ t ∈ parts i, t ∈ parts j → i = j) :
    Tiles (fun i => solid (occupiedSet q (parts i))) := by
  have h := (geometric_iff _ _).mp ((partition_iff _ _).mpr cell)
  constructor
  · intro x
    obtain ⟨_,⟨g,hg,rfl⟩,hx⟩ := h.1 x
    obtain ⟨i,hi⟩ := (covers g).mp hg
    rw [solid_move] at hx
    obtain ⟨y,⟨v,hv,ev⟩,hy⟩ := hx
    exact ⟨i,y,⟨g,hi,v,hv,ev⟩,hy⟩
  · intro i j ne
    have sep : ∀ x ∈ occupiedSet q (parts i), x ∉ occupiedSet q (parts j) := by
      rintro x ⟨g,hg,hx⟩ ⟨t,ht,hy⟩
      have e := (cell x).unique (y₁ := g) (y₂ := t)
        ⟨(covers _).mpr ⟨i,hg⟩,hx⟩ ⟨(covers _).mpr ⟨j,ht⟩,hy⟩
      exact ne (uniq i j g hg (e.symm ▸ ht))
    exact disjoint_solids sep

end Chair.Network
