import Chair.Existence
import Chair.FrameChoice

/-!
# Allowing either hand in the registered model

Every reflected binary chair has a proper representative that occupies
the same sites with the same markings. Normalizing each tile separately
preserves the unmarked partition. The full rule also implies the binary
rule before normalization, so the period theorem applies to both.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {v : Vec}

def normalize (T : Pose → Prop) (p : Pose) : Prop := ∃ q, T q ∧ properPose q = p

theorem GridTiling.normalize_binary (t : GridTiling allFrames binaryBetween T) :
    GridTiling rotations binaryBetween (normalize T) := by
  constructor
  · rintro _ ⟨q,hq,rfl⟩
    exact proper_frame (t.frame q hq)
  · intro x hx
    obtain ⟨p,hp,hm⟩ := t.cover x hx
    exact ⟨_,⟨p,hp,rfl⟩,(proper_cells p).mem_iff.mpr hm⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne x hx hy
    exact t.separate p hp q hq (fun e => ne (congrArg properPose e)) x
      ((proper_cells p).mem_iff.mp hx) ((proper_cells q).mem_iff.mp hy)
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    exact proper_binary (t.matchFaces p hp q hq (fun e => ne (congrArg properPose e)))

theorem normalize_partition (T : Pose → Prop) (xs : List Vec) :
    (∃ p, normalize T p ∧ (cells p).Perm xs) ↔ ∃ q, T q ∧ (cells q).Perm xs := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,he⟩
    exact ⟨p,hp,(proper_cells p).symm.trans he⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨_,⟨p,hp,rfl⟩,(proper_cells p).trans he⟩

theorem normalize_centers (T : Pose → Prop) (x : Vec) :
    HasCenter (normalize T) x ↔ HasCenter T x := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,e⟩
    exact ⟨p,hp,(proper_center p).symm.trans e⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨_,⟨p,hp,rfl⟩,(proper_center p).trans e⟩

theorem GridTiling.signed_no_center_period (t : GridTiling allFrames binaryBetween T)
    (period : ∀ x, HasCenter T x ↔ HasCenter T (add x v)) : v = zero := by
  apply t.normalize_binary.no_center_period
  intro x
  rw [normalize_centers,normalize_centers]
  exact period x

theorem GridTiling.signed_no_period (t : GridTiling allFrames binaryBetween T)
    (h : UnmarkedPeriod T v) : v = zero := by
  apply t.normalize_binary.no_unmarked_period
  intro xs
  rw [normalize_partition, normalize_partition]
  exact h xs

theorem GridTiling.forget_vectors (t : GridTiling allFrames fullBetween T) :
    GridTiling allFrames binaryBetween T :=
  ⟨t.frame,t.cover,t.separate,fun p hp q hq ne =>
    fullBetween_implies_binaryBetween (t.matchFaces p hp q hq ne)⟩

/-- Both registered rules admit a tiling. Under either rule no nonzero
translation preserves the unmarked partition, allowing all 48 signed frames. -/
theorem registered_aperiodicity :
    (∃ T, GridTiling allFrames binaryBetween T ∧ GridTiling allFrames fullBetween T) ∧
    (∀ T, (GridTiling allFrames binaryBetween T ∨ GridTiling allFrames fullBetween T) →
      ∀ v, UnmarkedPeriod T v → v = zero) := by
  refine ⟨⟨limitTiling,seed_tiling.2.forget_vectors,seed_tiling.2⟩,?_⟩
  intro T h v hv
  exact (h.elim id GridTiling.forget_vectors).signed_no_period hv

end Chair.Census
