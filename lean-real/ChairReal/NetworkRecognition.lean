import ChairReal.NetworkAlignCopy
import ChairReal.NetworkInteriors
import ChairReal.NetworkCross

/-! # Recognizing all placements from one reference network

Every actual tile belongs to a network. To compare two such networks,
move the intersection of their axis lines slightly so it and the two
starting points are all in cube interiors. Propagating both axes to the
common cube rules out oblique directions. Then disjointness forces the
integral offset, unless the networks already share a placement.
-/
noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Census Chair.Spatial.RealSpace
open Chair.Rotations Chair.Panels Chair.Contacts Set
open Chair.Spatial hiding chart

variable {q : ℕ} [NeZero q] {F : Family} {e : E3 ≃ᵢ E3}

private theorem simultaneous_cubes (hq : 1 < q) (cop : q.Coprime 210)
    (h : Lattice.Tiles (solid ↑(chair q)) F)
    (a : Anchored q F (IsometryEquiv.refl E3)) (b : Anchored q F e)
    {x y : E3} (hx : x ∈ interior (region q)) (hy : y ∈ interior (e '' region q)) :
    ∃ u v, Carries q F (IsometryEquiv.refl E3) u ∧ Carries q F e v ∧
      (allows x (block u) ∩ allows y (block v)).Nonempty := by
  let U := allows x (region q) ∩ allows y (e '' region q)
  have op : IsOpen U := (allows_open ..).inter (allows_open ..)
  have ne : U.Nonempty := ⟨0,by simpa [allows] using hx,by simpa [allows] using hy⟩
  obtain ⟨u,hu,nu⟩ := choose_cube x op ne (P := Carries q F (IsometryEquiv.refl E3))
    (fun z m => region_cover hq cop h a ⟨_,interior_subset m.1,rfl⟩)
  obtain ⟨v,hv,z,⟨_,zu⟩,zv⟩ := choose_cube y (op.inter (allows_open ..)) nu
    (P := Carries q F e) (fun _ m => region_cover hq cop h b (interior_subset m.1.2))
  exact ⟨u,v,hu,hv,z,zu,zv⟩

omit [NeZero q] in
private theorem axis_of_carrier {q : ℕ} [NeZero q] {u : E3 ≃ᵢ E3} {v : E3}
    (c : Carries q F e u) (hv : HasAxis e v) :
    u ∈ units ↑(chair q) F ∧ HasAxis u v := by
  obtain ⟨g,m,x,hx,rfl⟩ := c
  exact ⟨⟨_,m,_,hx,rfl⟩,unit_axis _ _ _ hv⟩

theorem common_axes (hq : 1 < q) (cop : q.Coprime 210)
    (h : Lattice.Tiles (solid ↑(chair q)) F)
    (a : Anchored q F (IsometryEquiv.refl E3)) (b : Anchored q F e) : AlignedFrame e := by
  apply cross_axes hq cop
  intro v w hv hw x hx y hy s t eq
  obtain ⟨u,p,hu,hp,ne⟩ := simultaneous_cubes hq cop h a b hx hy
  obtain ⟨mu,au⟩ := axis_of_carrier hu hv
  obtain ⟨mp,ap⟩ := axis_of_carrier hp hw
  have til := unit_tiling h
  obtain ⟨k,hk,z,⟨zu,zp⟩,zk⟩ := choose_cube (x + s • v)
    ((allows_open ..).inter (allows_open ..)) ne (P := (· ∈ units ↑(chair q) F))
    (fun _ _ => til.1 _)
  change z + (x + s • v) ∈ interior (block k) at zk
  refine ⟨k,axis_line til mu hk au (x := z+x) zu s ?_,axis_line til mp hk ap (x := z+y) zp t ?_⟩
  · rwa [add_assoc]
  · rwa [add_assoc,← eq]

private theorem share (hq : 1 < q) (cop : q.Coprime 210)
    (h : Lattice.Tiles (solid ↑(chair q)) F)
    (a : Anchored q F (IsometryEquiv.refl E3)) (b : Anchored q F e)
    {x : E3} (hx : x ∈ interior (region q)) (hy : x ∈ interior (e '' region q)) :
    ∃ g, motion g = e := by
  obtain ⟨u,v,⟨g,hg,c,hc,rfl⟩,⟨t,ht,d,hd,rfl⟩,z,zu,zv⟩ :=
    simultaneous_cubes hq cop h a b hx hy
  have mem (k : E3 ≃ᵢ E3) {p : Vec} (m : p ∈ chair q) :
      interior (block (unitMap k p)) ⊆ interior (k '' solid ↑(chair q)) := by
    rw [block,unit_image]
    exact interior_mono (image_mono fun _ n => ⟨p,m,n⟩)
  have eq : (motion g).trans (IsometryEquiv.refl E3) = (motion t).trans e := by
    by_contra bad
    exact Set.disjoint_left.mp (h.2 _ hg _ ht bad) (mem _ hc zu) (mem _ hd zv)
  refine ⟨g*t⁻¹,?_⟩
  ext1 y
  obtain ⟨r,rfl⟩ := (motion t).surjective y
  rw [← motion_mul,inv_mul_cancel_right]
  exact congrArg (fun k : E3 ≃ᵢ E3 => k r) eq


theorem registered_copy (hq : 1 < q) (cop : q.Coprime 210)
    (h : Lattice.Tiles (solid ↑(chair q)) F)
    (ref : motion (standardCopy q) ∈ F) : F ⊆ range motion := by
  intro f hf
  let e := (motion (standardCopy q)).symm.trans f
  have orig : (motion (standardCopy q)).trans e = f := by
    ext1 x
    simp [e]
  have a : Anchored q F (IsometryEquiv.refl E3) := by
    refine ⟨root,by decide +kernel,?_⟩
    have eq : (motion (standardCopy q)).trans (IsometryEquiv.refl E3) =
        motion (standardCopy q) := by ext1 x; rfl
    exact eq.symm ▸ ref
  have b : Anchored q F e := ⟨root,by decide +kernel,orig.symm ▸ hf⟩
  obtain ⟨rev,t,r,hr,d,pose,shift⟩ := reanchor q orig (common_axes hq cop h a b)
  have anchored : Anchored q F d := ⟨_,hr,pose.symm ▸ hf⟩
  suffices ∃ g, motion g = d by
    obtain ⟨g,rfl⟩ := this
    refine ⟨g * latticePose q zero ⟨r,zero⟩ hr,?_⟩
    rw [← pose]
    exact IsometryEquiv.ext fun x => motion_mul _ _ x
  by_cases overlap : ∃ x ∈ interior (region q), x ∈ interior (d '' region q)
  · obtain ⟨x,hx,hy⟩ := overlap
    exact share hq cop h a anchored hx hy
  · have sep : Disjoint (interior (region q)) (interior (transform rev t '' region q)) := by
      rw [← shift,Set.disjoint_left]
      exact fun _ hx hy => overlap ⟨_,hx,hy⟩
    have odd := Offsets.admissible_odd (q := q) (by simpa using cop)
    obtain ⟨rfl,k,rfl⟩ := field_alignment (NeZero.pos q) odd sep
    exact translate_registered shift

theorem recognize (hq : 1 < q) (cop : q.Coprime 210)
    (h : Lattice.Tiles (solid ↑(chair q)) F) : NormalForm q F := by
  obtain ⟨f,hf,_⟩ := h.1 0
  let e := (motion (standardCopy q)).symm.trans f
  have h' := looking_tiles h e
  have ref : motion (standardCopy q) ∈ looking e F := by
    change (motion (standardCopy q)).trans e ∈ F
    rwa [show (motion (standardCopy q)).trans e = f by ext1 x; simp [e]]
  have complete : motion '' chart (looking e F) = looking e F :=
    image_preimage_eq_of_subset (registered_copy hq cop h' ref)
  have cell : CellTiles ↑(chair q) (chart (looking e F)) := by
    rw [← partition_iff,geometric_iff,complete]
    exact h'
  obtain ⟨d,T,base,proj,t,eq⟩ := registered_classes hq cop cell ref
  refine ⟨e.symm,d,T,base,proj,t,?_⟩
  rw [← eq,complete]
  ext g
  constructor
  · rintro ⟨u,hu,rfl⟩
    change (u.trans e.symm).trans e ∈ F
    rwa [show (u.trans e.symm).trans e = u by ext1 x; simp]
  · intro k
    exact ⟨g.trans e,k,IsometryEquiv.ext fun x => e.symm_apply_apply _⟩

end Chair.Network
