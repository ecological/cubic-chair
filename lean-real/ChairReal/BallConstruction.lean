import Chair.BallPacking
import Chair.BallConnectivity
import ChairReal.BallSymmetry
import ChairReal.BallRigidity

/-!
# Constructing Euclidean tilings by the edited three-ball

All binary tilings give actual tilings by the unmarked solid P. Once P
is rigid, we can recover every symmetry of an edited tiling from the
proper marked symmetries of the originating chair tiling.
-/
noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Chair.Spatial Chair.Census
open Chair.Dissection Chair.Rotations Chair.Contacts Set

variable {T : Pose → Prop}

theorem binary_edit (t : GridTiling rotations binaryBetween T) :
    tiles paper (edited T) ∧ ∀ f ∈ edited T, Proper f :=
  ⟨edited_tiling BallPacking.small (fun _ => rfl) T t.frame
    (BallPacking.partition t), edited_proper T t.frame⟩

private theorem signed {h : Vec} (hh : h ∈ rotations) : h ∈ allFrames :=
  (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp hh))

theorem edit_inj {p q : Pose} (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    (eq : editPose p = editPose q) : p = q := by
  have h : p.h = q.h := by
    have a : ∀ r ∈ rotations, act r identity = r := by decide +kernel
    exact (a _ hp).symm.trans ((congrArg Pose.h eq).trans (a _ hq))
  have d := congrArg Pose.d eq
  simp only [editPose,composePose,h,add,twice,Vec.mk.injEq] at d
  obtain ⟨r,⟨x,y,z⟩⟩ := p
  obtain ⟨s,⟨u,v,w⟩⟩ := q
  simp only [Pose.mk.injEq,Vec.mk.injEq] at h d ⊢
  exact ⟨h,by omega⟩


private theorem same_placement {f g : E3 ≃ᵢ E3}
    (h : f '' solid paper = g '' solid paper) : f = g := by
  have eq := paper_rigid (f.trans g.symm) (by
    change (fun x => g.symm (f x)) '' solid paper = _
    rw [← image_image (f := f) (g := g.symm),h]
    simp only [image_image, IsometryEquiv.symm_apply_apply, image_id'])
  apply IsometryEquiv.ext
  intro x
  have a : g.symm (f x) = x := DFunLike.congr_fun eq x
  exact g.symm.injective (a.trans (g.symm_apply_apply x).symm)

private theorem forward {e : E3 ≃ᵢ E3} (h : preserves paper (edited T) e)
    {f : E3 ≃ᵢ E3} (hf : f ∈ edited T) : f.trans e ∈ edited T := by
  have ms : e '' (f '' solid paper) ∈ shapes paper (edited T) :=
    h ▸ (show e '' (f '' solid paper) ∈ Set.image e '' shapes paper (edited T)
      from ⟨_,⟨f,hf,rfl⟩,rfl⟩)
  obtain ⟨g,hg,eg⟩ := ms
  rw [Set.image_image] at eg
  exact (same_placement (f := g) (g := f.trans e) eg) ▸ hg

private theorem backward {e : E3 ≃ᵢ E3} (h : preserves paper (edited T) e)
    {f : E3 ≃ᵢ E3} (hf : f ∈ edited T) :
    ∃ g ∈ edited T, g.trans e = f := by
  have ms : f '' solid paper ∈ Set.image e '' shapes paper (edited T) := by
    rw [show Set.image e '' shapes paper (edited T) = _ from h]
    exact ⟨_,hf,rfl⟩
  obtain ⟨_,⟨g,hg,rfl⟩,eq⟩ := ms
  rw [Set.image_image] at eq
  exact ⟨_,hg,same_placement (f := g.trans e) eq⟩

private theorem detects {e f : E3 ≃ᵢ E3} {p q g : Pose} (hp : p.h ∈ rotations)
    (hq : q.h ∈ rotations) (hg : g.h ∈ rotations)
    (he : inCoords e = gridMotion (scale g)) (hf : inCoords f = gridMotion (editPose p))
    (hw : inCoords (f.trans e) = gridMotion (editPose q)) : composePose g p = q := by
  have hgp := rotation_product _ hg _ hp
  exact edit_inj hgp hq (gridMotion_inj (signed (edit_frame hgp))
    (signed (edit_frame hq)) ((physical e f g p he hf).symm.trans hw))

theorem symmetry_descent (t : GridTiling rotations binaryBetween T)
    (e : E3 ≃ᵢ E3) (h : preserves paper (edited T) e) :
    ∃ g, ProperMarkedSym T g ∧ inCoords e = gridMotion (scale g) := by
  obtain ⟨p,hp,_⟩ := t.cover ones (by unfold Site; decide)
  obtain ⟨f,hf⟩ := edit_exists (t.frame _ hp)
  obtain ⟨q,hq,hw⟩ := (edited_iff T _).mp (forward h
    ((edited_iff T _).mpr ⟨p,hp,hf⟩))
  let g := composePose q (inversePose p)
  have hg : g.h ∈ rotations :=
    rotation_product _ (t.frame _ hq) _ (transpose_spec _ (t.frame _ hp)).1
  have gp : composePose g p = q := by
    rw [show g = composePose q (inversePose p) from rfl,pose_assoc,inverse_left (t.frame _ hp),compose_root (t.frame _ hq)]
  have ge : inCoords e = gridMotion (scale g) := by
    obtain ⟨u,hu⟩ := exists_inCoords (gridMotion_isometry (g := scale g) (signed hg))
    have eu : f.trans u = f.trans e :=
      inCoords_injective (by rw [physical u f g p hu hf,gp,hw])
    have eq : u = e := by
      apply IsometryEquiv.ext
      intro x
      obtain ⟨y,rfl⟩ := f.surjective x
      exact DFunLike.congr_fun eu y
    exact eq ▸ hu
  refine ⟨g,⟨⟨signed hg,?_⟩,(mem_rotations_iff _).mp hg⟩,ge⟩
  have norm {a : Pose} (ha : T a) : properPose (composePose g a) = composePose g a :=
    if_pos ((mem_rotations_iff _).mp (rotation_product _ hg _ (t.frame _ ha)))
  intro b
  constructor
  · intro hb
    obtain ⟨w,ew⟩ := edit_exists (t.frame _ hb)
    obtain ⟨u,hu,wu⟩ := backward h ((edited_iff _ _).mpr ⟨b,hb,ew⟩)
    obtain ⟨a,ha,ea⟩ := (edited_iff _ _).mp hu
    exact ⟨a,ha,(norm ha).trans (detects (t.frame _ ha) (t.frame _ hb) hg ge ea
      (wu.symm ▸ ew))⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨u,ea⟩ := edit_exists (t.frame _ ha)
    obtain ⟨b,hb,eb⟩ := (edited_iff _ _).mp (forward h
      ((edited_iff _ _).mpr ⟨a,ha,ea⟩))
    rw [norm ha,detects (t.frame _ ha) (t.frame _ hb) hg ge ea eb]
    exact hb

private theorem scale_injective : Function.Injective scale := by
  rintro ⟨h,⟨x,y,z⟩⟩ ⟨k,⟨a,b,c⟩⟩ eq
  simp only [scale,twice,add,Pose.mk.injEq,Vec.mk.injEq] at eq ⊢
  exact ⟨eq.1,by omega⟩

theorem edited_count (t : GridTiling rotations binaryBetween T) {gs : List Pose}
    (m : Enumerates (ProperMarkedSym T) gs) :
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ preserves paper (edited T) e) ∧ es.length = gs.length ∧
      ∀ e ∈ es, Proper e := by
  let P (x : Pose) := ∃ g, ProperMarkedSym T g ∧ scale g = x
  have enum : Enumerates P (gs.map scale) :=
    ⟨m.1.map scale_injective, fun _ => by simp only [List.mem_map,m.2,P]⟩
  have signedP : ∀ x, P x → x.h ∈ allFrames := by
    rintro _ ⟨_,hg,rfl⟩
    exact hg.1.1
  have equiv (e : E3 ≃ᵢ E3) : preserves paper (edited T) e ↔
      ∃ x, P x ∧ inCoords e = gridMotion x := by
    constructor
    · intro he
      obtain ⟨g,hg,eq⟩ := symmetry_descent t e he
      exact ⟨_,⟨g,hg,rfl⟩,eq⟩
    · rintro ⟨_,⟨g,hg,rfl⟩,eq⟩
      exact symmetry_lift t.frame hg eq
  obtain ⟨es,nd,c,len⟩ := grid_lists enum signedP equiv
  refine ⟨es,nd,c,len.trans (List.length_map _),?_⟩
  intro e he
  obtain ⟨_,hg,eq⟩ := symmetry_descent t e ((c e).mp he)
  exact (proper_grid eq).mpr hg.2

/-- The bound for every tiling produced by making the eight exchanges. -/
theorem edited_bound (t : GridTiling rotations binaryBetween T) :
    tiles paper (edited T) ∧ (∀ f ∈ edited T, Proper f) ∧
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ preserves paper (edited T) e) ∧ es.length ≤ 8 ∧
      ∀ e ∈ es, Proper e := by
  obtain ⟨_,_,_,m,_,b,_⟩ := symmetry_bounds t
  obtain ⟨es,nd,all,len,pr⟩ := edited_count t m.2.1
  exact ⟨(binary_edit t).1,(binary_edit t).2,es,nd,all,len.trans_le b,pr⟩

/-- The existence and sharp example of Theorem B. The list is exhaustive
for the unmarked closed sets, and the individual solid has no symmetry.
The separate recognition problem concerns arbitrary tilings by P. -/
theorem theoremB_construction :
    paper.length = 56 ∧ paper.Nodup ∧ (∀ a ∈ paper, FacePath paper a lastCube) ∧
    Nonempty (↥(solid paper) ≃ₜ ↥(Metric.closedBall (0 : E3) 1)) ∧
    (∀ e : E3 ≃ᵢ E3, e '' solid paper = solid paper → e = IsometryEquiv.refl E3) ∧
    ∃ F, tiles paper F ∧ (∀ f ∈ F, Proper f) ∧
      ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
        (∀ e, e ∈ es ↔ preserves paper F e) ∧ es.length = 8 ∧ ∀ e ∈ es, Proper e := by
  obtain ⟨es,nd,all,len,pr⟩ := edited_count seed_tiling.1 seed_enumerations.1.2.1
  exact ⟨paper_ball.1,paper_ball.2.1,paper_connected,paper_ball.2.2,paper_rigid,
    edited limitTiling,(binary_edit seed_tiling.1).1,(binary_edit seed_tiling.1).2,
    es,nd,all,len.trans seed_enumerations.2.2.1,pr⟩

end Chair.BallTopology
