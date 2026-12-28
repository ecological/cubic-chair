import ChairReal.NetworkRecovery

/-!
# Trivial stabilizers of the constructed group tilings

One placement determines the entire node lattice in its network. Its
image under a left multiplier determines the target lattice. Hence
the rigidity argument applies even when the multiplier is allowed
to permute networks carrying different registered chair tilings.
-/

noncomputable section
namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Census Chair.Lattice Chair.Spatial
open Chair.Spatial.RealSpace Chair.Panels Set

variable {q : ℕ} {d : Fin q → Vec} {T : Fin q → Pose → Prop}

private def atPoint (x : Vec) : E3 := euclid (gridPoint ℝ x)

private theorem comp_add (x y : Vec) (j : Fin 3) :
    component (add x y) j = component x j + component y j := by
  fin_cases j <;> rfl

private theorem comp_one (i : Fin 3) : component ones i = 1 := by
  fin_cases i <;> rfl

private theorem value_at (g : Γ) (v w : Vec)
    (h : dbl (point g v) = add (twice w) (act g.2.val ones)) :
    motion g (atPoint v) = atPoint w := by
  let r : Chair.Orthant.Ray ℝ := fun j => gridPoint ℝ v j - 1/2
  have m : atPoint v = halfShift (euclid r) := by
    apply euclid.symm.injective
    funext i
    change gridPoint ℝ v i = gridPoint ℝ v i - 1/2 + 1/2
    ring
  rw [m,motion,conjugate_apply]
  apply euclid.symm.injective
  funext j
  obtain ⟨i,rfl⟩ := (signedRows _ (pose_signed g)).1 j
  let k := poseAxis (pose g).h i
  change inCoords (rigid g) r k + 1/2 = gridPoint ℝ w k
  rw [rigid_coords,motionCoord (pose_signed g)]
  have u := congrArg (fun x => component x k) h
  change component (dbl (add (pose g).d (act (pose g).h v))) k =
    component (add (twice w) (act (pose g).h ones)) k at u
  simp only [dbl,twice,comp_add,k,signedCoord (pose_signed g),comp_one] at u
  unfold r gridPoint
  split <;> rename_i he <;> simp only [he,if_true] at u <;>
    have z := congrArg (Int.cast (R := ℝ)) u <;> push_cast at z <;> linarith

private theorem placement_point (q : ℕ) (a : Vec) (p : Pose) (hp : p.h ∈ rotations) (v : Vec) :
    motion (latticePose q a p hp) (atPoint v) =
      atPoint (add (scale (6*q) (site q a p.d)) (add (scale (halfPitch q) ones) (act p.h v))) := by
  apply value_at
  rw [← physical_eq]
  simp only [physical,nodeCenter,dbl,twice,act_add,site,halfPitch]
  change _ = add _ (act p.h ones)
  simp only [scale,add,Vec.mk.injEq]
  constructor
  · ring
  constructor <;> ring

private theorem placement_origin (q : ℕ) (a : Vec) (p : Pose) (hp : p.h ∈ rotations) :
    motion (latticePose q a p hp) (atPoint zero) = location q a p.d := by
  rw [placement_point,act_zero]
  unfold atPoint location offset
  rw [← map_add]
  apply congrArg euclid
  funext j
  fin_cases j <;> simp [gridPoint,component,scale,halfPitch,add,ones,zero]


private theorem site_action (p : Pose) (hp : p.h ∈ rotations) (v : Vec) (hv : Site v) :
    Site (cell p v) := by
  have odd (i : Fin 3) : component v i % 2 = 1 := by
    fin_cases i
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2
  have hr : p.h ∈ allFrames := (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp hp))
  have step (j : Fin 3) : component (cell p v) j % 2 = 1 := by
    obtain ⟨i,rfl⟩ := (signedRows _ hr).1 j
    rw [cell,twice,comp_add,comp_add,signedCoord hr]
    have := odd i
    split <;> omega
  exact ⟨step 0,step 1,step 2⟩

private def localNode (q : ℕ) (v : Vec) := atPoint (scale (halfPitch q) v)

private theorem placement_node (q : ℕ) (a : Vec) (p : Pose) (hp : p.h ∈ rotations)
    {v z : Vec} (eq : cell p v = logical z) :
    motion (latticePose q a p hp) (localNode q v) = offset q (site q a z) := by
  have e : offset q (site q a z) = atPoint (scale (6*q) (site q a z)) := by
    apply congrArg euclid
    funext j
    fin_cases j <;> simp [gridPoint,component,scale]
  rw [localNode,placement_point,act_scale,e]
  apply congrArg atPoint
  simp only [cell,add,twice,logical,sub,ones,Vec.mk.injEq] at eq
  simp only [site,halfPitch,add,scale,Vec.mk.injEq,ones]
  obtain ⟨hx,hy,hz⟩ := eq
  constructor
  · linarith only [congrArg (fun a => (q : ℤ)^2*a) hx]
  constructor
  · linarith only [congrArg (fun a => (q : ℤ)^2*a) hy]
  · linarith only [congrArg (fun a => (q : ℤ)^2*a) hz]

private theorem placement_lattice (q : ℕ) (a : Vec) (p : Pose) (hp : p.h ∈ rotations) :
    motion (latticePose q a p hp) '' (localNode q '' {v | Site v}) = nodes q a := by
  ext x
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    have repr (u : Vec) (hu : Site u) : ∃ z, u = logical z := by
      obtain ⟨x,y,z⟩ := u
      refine ⟨⟨(x+1)/2,(y+1)/2,(z+1)/2⟩,?_⟩
      simp only [logical,twice,add,sub,ones,Site,Vec.mk.injEq] at *
      omega
    obtain ⟨z,hz⟩ := repr _ (site_action p hp v hv)
    exact ⟨z,placement_node _ _ _ _ hz⟩
  · rintro ⟨z,rfl⟩
    have hz : Site (logical z) := by simp only [Site,logical,twice,add,sub,ones]; omega
    have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hp).1
    let v := cell (inversePose p) (logical z)
    have h : cell p v = logical z := by
      apply cell_inj hi
      rw [← compose_cell,inverse_left hp]
      simp [Chair.Contacts.root,cell,twice,act,coord,add,v]
    exact ⟨_,⟨v,site_action _ hi _ hz,rfl⟩,placement_node _ _ _ _ h⟩

private theorem centers_eq (ht : ∀ i, GridTiling rotations binaryBetween (T i)) :
    chairCenters d T = (fun g => motion g (atPoint zero)) '' placements d T := by
  ext x
  constructor
  · rintro ⟨i,_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨i,p,hp,(ht i).frame _ hp,rfl⟩,placement_origin _ _ _ _⟩
  · rintro ⟨_,⟨i,p,hp,r,rfl⟩,rfl⟩
    exact ⟨i,p.d,⟨p,hp,rfl⟩,placement_origin _ _ _ _⟩


private theorem mul_proper {g t : Γ} (ht : t ∈ placements d T)
    (hm : g*t ∈ placements d T) : Proper (motion g) := by
  have hrot {s : Γ} (h : s ∈ placements d T) : (pose s).h ∈ rotations := by
    obtain ⟨_,_,_,r,rfl⟩ := h
    exact r
  apply (proper_conjugate _ _).mpr
  apply (proper_grid (rigid_coords g)).mpr
  apply (mem_rotations_iff _).mp
  have r := rotation_product _ (hrot hm) _ (transpose_spec _ (hrot ht)).1
  rw [pose_mul] at r
  change act (act (pose g).h (pose t).h) (transposeFrame (pose t).h) ∈ rotations at r
  rw [act_compose,(transpose_spec _ (hrot ht)).2.2.1] at r
  have id : ∀ a ∈ allFrames, act a identity = a := by decide +kernel
  rwa [id _ (pose_signed g)] at r

/-- Every choice of the registered chair tilings works independently.
The offsets may be any admissible family based at the origin. -/
theorem placements_stabilizer (hq : 1 < q) (base : ∃ i, d i = zero)
    (hd : Offsets.Projects d) (ht : ∀ i, GridTiling rotations binaryBetween (T i))
    {g : Γ} (perm : (fun t => g*t) '' placements d T = placements d T) : g = 1 := by
  have move (t) (h : t ∈ placements d T) : g*t ∈ placements d T :=
    perm ▸ (show g*t ∈ (fun t => g*t) '' placements d T from ⟨t,h,rfl⟩)
  have maps (i : Fin q) : ∃ j, ∀ x ∈ nodes q (d i), motion g x ∈ nodes q (d j) := by
    obtain ⟨p,hp,_⟩ := (ht i).cover ones (by unfold Site; decide)
    let r := (ht i).frame p hp
    obtain ⟨j,t,_,s,eq⟩ := move _ ⟨i,p,hp,r,rfl⟩
    refine ⟨j,?_⟩
    rw [← placement_lattice q (d i) p r,← placement_lattice q (d j) t s,← eq]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,motion_mul _ _ _⟩
  have stable : motion g '' chairCenters d T = chairCenters d T := by
    rw [centers_eq ht,Set.image_image]
    simp only [← motion_mul]
    have m := congrArg (Set.image (fun t => motion t (atPoint zero))) perm
    rw [Set.image_image] at m
    exact m
  have proper : Proper (motion g) := by
    obtain ⟨i,_⟩ := base
    obtain ⟨p,hp,_⟩ := (ht i).cover ones (by unfold Site; decide)
    have m : latticePose q (d i) p ((ht i).frame _ hp) ∈ placements d T :=
      ⟨i,p,hp,_,rfl⟩
    exact mul_proper m (move _ m)
  have k := network_rigidity hq base ((regions_iff_projections (by omega) d).mpr hd)
    ht _ proper maps stable
  apply motion_injective
  ext1 x
  exact k x |>.trans (motion_one x).symm

/-- Existence of a left factorization with trivial stabilizer, on the
same finite tile as the universal statement of Corollary 1. -/
theorem free_group_example [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) :
    (tileSet ↑(chair q)).Finite ∧ ∃ S, LeftTiles (tileSet ↑(chair q)) S ∧
      ∀ g : Γ, (fun t => g*t) '' S = S → g = 1 := by
  have hd := Offsets.direction_projects cop
  have base : ∃ i, Offsets.progression q Offsets.direction i = zero :=
    ⟨⟨0,by omega⟩,by simp [Offsets.progression,zero]⟩
  have ht : ∀ _ : Fin q, GridTiling rotations binaryBetween limitTiling := fun _ => seed_tiling.1
  exact ⟨finite_tile (Finset.finite_toSet _),_,(realize_networks hq cop hd ht).1,
    fun _ h => placements_stabilizer hq base hd ht h⟩

end Chair.Network
