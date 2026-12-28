import Chair.TheoremD
import Chair.Flicker

/-! # Theorem E, Appendix B

Families are registered on the fixed grid of the appendices. All signed
placements are admitted for Flicker's rule. The two choices of a lift
are distinguished by their placed colors.
-/
namespace Chair.Census.Flicker
open Chair.Dissection Chair.Contacts Chair.Rotations Chair.Census.Junction

def erased (X : (Pose → Prop) → Prop) (P : List Vec → Prop) : Prop :=
  ∃ T, X T ∧ partition T = P

theorem ordinary_seed (v : Vec) : Ordinary (translate v limitTiling) := by
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ ne ha
  rw [relative_move (id_rot v) (limit_frame hp)]
  exact (limit_pair hp hq (by rintro rfl; exact ne rfl)).2 (adjacent_unmove (id_rot v) ha)

theorem replace_exception {T : Pose → Prop} (t : X₂ T) :
    ∃ U, X₂ U ∧ Ordinary U ∧ partition U = partition T := by
  by_cases o : Ordinary T
  · exact ⟨T,t,o,rfl⟩
  have e : Exceptional T := Classical.byContradiction fun n => o ((ordinary_iff t).mpr n)
  obtain ⟨s,hs,v,rfl⟩ := (classify T).mp ⟨t,e⟩
  exact ⟨_,translate_legal seed_tiling.1 v,ordinary_seed v,
    partition_translate (theoremD.2.2.2.2 s hs).1.symm v⟩

theorem erase_projection (S : Pose → Prop) : partition (π S) = partition S :=
  funext fun xs => propext (normalize_partition S xs)

theorem same_erased : erased X₂ = erased X₃ ∧ erased X₃ = erased Xₐ := by
  refine ⟨?_,by rw [show Xₐ = X₃ from funext fun S => propext (arrow_iff_color S)]⟩
  funext P
  apply propext
  constructor
  · rintro ⟨T,t,rfl⟩
    obtain ⟨U,u,o,eq⟩ := replace_exception t
    obtain ⟨S,hS,rfl⟩ := (image_iff U).mpr ⟨u,o⟩
    exact ⟨S,hS,(erase_projection S).symm.trans eq⟩
  · rintro ⟨S,s,rfl⟩
    exact ⟨π S,s.project,erase_projection S⟩

theorem six_missing (T : Pose → Prop) :
    (X₂ T ∧ ¬ ∃ S, X₃ S ∧ π S = T) ↔ ∃ s ∈ six, ∃ v, T = translate v (tiling s) := by
  rw [← classify]
  exact ⟨fun h => ⟨h.1,(missing_iff h.1).mp h.2⟩,fun h => ⟨h.1,(missing_iff h.1).mpr h.2⟩⟩

/-- Both images, both distinct lifts, the precise missing translation
classes and equality of unmarked partitions of all three spaces. -/
theorem theoremE :
    (∀ T, ((∃ S, Xₐ S ∧ π S = T) ↔ X₂ T ∧ Ordinary T) ∧
      ((∃ S, X₃ S ∧ π S = T) ↔ X₂ T ∧ Ordinary T)) ∧
    (∀ T, X₂ T → Ordinary T → T ≠ otherHand T ∧
      ∀ S, ((X₃ S ∧ π S = T) ↔ (S = T ∨ S = otherHand T)) ∧
           ((Xₐ S ∧ π S = T) ↔ (S = T ∨ S = otherHand T))) ∧
    (six.Nodup ∧ six.length = 6 ∧
      (∀ T, (X₂ T ∧ ¬ ∃ S, X₃ S ∧ π S = T) ↔ ∃ s ∈ six, ∃ v, T = translate v (tiling s)) ∧
      (∀ s ∈ six, ∀ u ∈ six, ∀ v w,
        translate v (tiling s) = translate w (tiling u) → s = u ∧ v = w)) ∧
    erased X₂ = erased X₃ ∧ erased X₃ = erased Xₐ := by
  refine ⟨fun T => ⟨arrow_image_iff T,image_iff T⟩,?_,
    ⟨theoremD.1,theoremD.2.1,six_missing,theoremD.2.2.2.1⟩,same_erased⟩
  intro T t o
  obtain ⟨ne,h⟩ := two_lifts t o
  exact ⟨ne,fun S => ⟨h S,by rw [arrow_iff_color]; exact h S⟩⟩

end Chair.Census.Flicker
