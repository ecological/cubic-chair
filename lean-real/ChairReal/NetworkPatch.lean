import ChairReal.NetworkUnit

/-! # The periodic subfamily seen from any one physical copy

The chart is an arbitrary Euclidean motion. It need only place one
proper logical pose at an actual tile. Reciprocal port links force
an entire periodic region of cubes belonging to the given family.
-/
noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Census Chair.Spatial.RealSpace
open Chair.Rotations Chair.Panels Chair.Contacts Set
open Chair.Spatial hiding chart

def looking (e : E3 ≃ᵢ E3) (F : Family) : Family := {f | f.trans e ∈ F}

theorem looking_tiles {L : Set E3} {F : Family} (h : Lattice.Tiles L F)
    (e : E3 ≃ᵢ E3) : Lattice.Tiles L (looking e F) := by
  constructor
  · intro x
    obtain ⟨f,hf,y,hy,ey⟩ := h.1 (e x)
    have k : (f.trans e.symm).trans e = f := by ext1 z; simp
    exact ⟨f.trans e.symm,show (f.trans e.symm).trans e ∈ F by rwa [k],
      y,hy,by simp [ey]⟩
  · intro f hf g hg ne
    have diff : f.trans e ≠ g.trans e := by
      intro eq
      exact ne (IsometryEquiv.ext fun x => e.injective (congrArg (fun t => t x) eq))
    have sep := h.2 _ hf _ hg diff
    have img (f : E3 ≃ᵢ E3) : interior (f.trans e '' L) = e '' interior (f '' L) := by
      change interior ((fun x => e (f x)) '' L) = _
      rw [← image_image]
      exact (e.toHomeomorph.image_interior _).symm
    rw [img,img] at sep
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => Set.disjoint_left.mp sep ⟨_,h₁,rfl⟩ ⟨_,h₂,rfl⟩

variable {q : ℕ} [NeZero q] {F : Family}

def Anchored (q : ℕ) (F : Family) (e : E3 ≃ᵢ E3) : Prop :=
  ∃ p : Pose, ∃ hp : p.h ∈ rotations, (motion (latticePose q zero p hp)).trans e ∈ F

def Carries (q : ℕ) [NeZero q] (F : Family) (e : E3 ≃ᵢ E3) (u : E3 ≃ᵢ E3) : Prop :=
  ∃ g : Γ, (motion g).trans e ∈ F ∧ ∃ v ∈ chair q, u = unitMap ((motion g).trans e) v

theorem region_cover (hq : 1 < q) (cop : q.Coprime 210)
    (h : Lattice.Tiles (solid ↑(chair q)) F)
    {e : E3 ≃ᵢ E3} (anchorAt : Anchored q F e) {x : E3} (hx : x ∈ e '' region q) :
    ∃ u, Carries q F e u ∧ x ∈ u '' Lattice.voxel zero := by
  let S := chart (looking e F)
  let T := AtGrid q S (anchor q)
  obtain ⟨p,hp,he⟩ := anchorAt
  have m : T p := (at_placement _ hp).mpr he
  obtain ⟨sep,links⟩ := chart_links hq cop (looking_tiles h e)
  have t := logical_grid hq sep links m hp
  rw [← network_region hq cop t] at hx
  obtain ⟨y,⟨z,⟨g,⟨r,hr,hg,rfl⟩,v,hv,eq⟩,hy⟩,rfl⟩ := hx
  let k := latticePose q zero r hg
  have mem : (motion k).trans e ∈ F := (at_placement r hg).mp hr
  refine ⟨_,⟨k,mem,v,hv,rfl⟩,?_⟩
  rw [unit_image]
  rw [← eq] at hy
  obtain ⟨w,rfl⟩ := (motion k).surjective y
  exact ⟨w,(voxel_move k v w).mp hy,rfl⟩

end Chair.Network
