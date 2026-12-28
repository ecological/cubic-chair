import Chair.BallTest
import ChairReal.BallRealization

/-!
# Sending symmetries across the 56-cube exchange

The proper marked symmetries of the grid act on the actual edited solids.
A general displacement is doubled when converting to the physical scale.
For the infinite seed all eight displacements vanish.
-/

noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Chair.Spatial Chair.Census
open Chair.Dissection Chair.Rotations Set

def shapes (L : List Cell) (F : Set (E3 ≃ᵢ E3)) : Set (Set E3) :=
  (fun f : E3 ≃ᵢ E3 => f '' solid L) '' F

def preserves (L : List Cell) (F : Set (E3 ≃ᵢ E3)) (e : E3 ≃ᵢ E3) : Prop :=
  Set.image e '' shapes L F = shapes L F

private theorem scaled_edit (g p : Pose) :
    composePose (scale g) (editPose p) = editPose (composePose g p) := by
  simp only [editPose,composePose,scale,twice,act_compose,act_add]
  simp only [add,Pose.mk.injEq,Vec.mk.injEq]
  exact ⟨trivial, by omega⟩

theorem physical (e f : E3 ≃ᵢ E3) (g p : Pose)
    (he : inCoords e = gridMotion (scale g)) (hf : inCoords f = gridMotion (editPose p)) :
    inCoords (f.trans e) = gridMotion (editPose (composePose g p)) := by
  funext x
  rw [← scaled_edit, gridMotion_compose, ← he, ← hf]
  simp only [inCoords, IsometryEquiv.trans_apply, euclid.apply_symm_apply]

theorem edit_exists {p : Pose} (hp : p.h ∈ rotations) :
    ∃ f, inCoords f = gridMotion (editPose p) :=
  exists_inCoords (gridMotion_isometry ((mem_allFrames_iff _).mpr
    (.inl ((mem_rotations_iff _).mp (edit_frame hp)))))

theorem edited_iff (T : Pose → Prop) (f : E3 ≃ᵢ E3) :
    f ∈ edited T ↔ ∃ p, T p ∧ inCoords f = gridMotion (editPose p) := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,e⟩
    exact ⟨_,hp,e⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨_,⟨p,hp,rfl⟩,e⟩

private theorem ordinary_action {T : Pose → Prop} (fr : ∀ p, T p → p.h ∈ rotations)
    {g : Pose} (hg : ProperMarkedSym T g) (p : Pose) :
    T p ↔ ∃ q, T q ∧ composePose g q = p := by
  have gp := (mem_rotations_iff _).mpr hg.2
  rw [hg.1.2 p]
  refine exists_congr fun q => and_congr_right fun hq => ?_
  have h : (composePose g q).h ∈ rotations := rotation_product _ gp _ (fr q hq)
  rw [show properPose (composePose g q) = composePose g q from
    if_pos ((mem_rotations_iff _).mp h)]

theorem symmetry_lift {T : Pose → Prop} (fr : ∀ p, T p → p.h ∈ rotations)
    {e : E3 ≃ᵢ E3} {g : Pose} (hg : ProperMarkedSym T g)
    (he : inCoords e = gridMotion (scale g)) :
    preserves paper (edited T) e := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨f,hf,rfl⟩,rfl⟩
    obtain ⟨p,hp,eq⟩ := (edited_iff _ _).mp hf
    have hm := (ordinary_action fr hg _).mpr ⟨p,hp,rfl⟩
    refine ⟨f.trans e,(edited_iff _ _).mpr ⟨_,hm,physical e f g p he eq⟩,?_⟩
    rw [Set.image_image]; rfl
  · rintro _ ⟨f,hf,rfl⟩
    obtain ⟨q,hq,eq⟩ := (edited_iff _ _).mp hf
    obtain ⟨p,hp,rfl⟩ := (ordinary_action fr hg _).mp hq
    obtain ⟨d,hd⟩ := edit_exists (fr _ hp)
    have ed : d.trans e = f := inCoords_injective ((physical e d g p he hd).trans eq.symm)
    refine ⟨_,⟨d,(edited_iff _ _).mpr ⟨p,hp,hd⟩,rfl⟩,?_⟩
    rw [Set.image_image, ← ed]; rfl

/-- Eight distinct proper Euclidean motions of the edited seed.
This conclusion by itself is a lower bound. -/
theorem eight_symmetries :
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ es.length = 8 ∧
      ∀ e ∈ es, Proper e ∧ preserves paper (edited limitTiling) e := by
  let P (e : E3 ≃ᵢ E3) := ∃ g, ProperMarkedSym limitTiling g ∧ inCoords e = gridMotion g
  obtain ⟨es,nd,all,len⟩ := grid_lists (Q := P) seed_enumerations.1.2.1
    (fun _ h => h.1.1) (fun _ => Iff.rfl)
  refine ⟨es,nd,len.trans seed_enumerations.2.2.1,?_⟩
  intro e he
  obtain ⟨g,hg,eq⟩ := (all e).mp he
  refine ⟨(proper_grid eq).mpr hg.2,symmetry_lift seed_tiling.1.frame hg ?_⟩
  have mem := (seed_enumerations.1.2.1.2 g).mpr hg
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  exact eq

end Chair.BallTopology
