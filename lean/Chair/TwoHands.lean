import Chair.Extension
import Chair.HandLocal

/-!
# Both directional decorations of a registered binary tiling (§5)

Changing hand means exchanging the first two local axes of every
chair, with no motion of the underlying binary tiles. The 32-contact
list is invariant under the corresponding conjugation.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {p q : Pose}

def exchange (p : Pose) : Pose := ⟨act p.h J, p.d⟩
def otherHand (T : Pose → Prop) (p : Pose) : Prop := ∃ q, T q ∧ exchange q = p

def conjugateJ (p : Pose) : Pose := ⟨act J (act p.h J), act J p.d⟩

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

theorem contact_reflection :
    ((ordinary ++ exceptional).map conjugateJ).Perm (ordinary ++ exceptional) := by
  decide +kernel

theorem exchange_twice (hp : p.h ∈ allFrames) : exchange (exchange p) = p := by
  have e : act J J = identity := by decide +kernel
  simp only [exchange,act_compose,e]
  have f : ∀ r ∈ allFrames, act r identity = r := by decide +kernel
  rw [f _ hp]

theorem exchange_spec (hp : p.h ∈ rotations) :
    determinant (exchange p).h = -1 ∧ properPose (exchange p) = p := by
  have f : ∀ r ∈ rotations, determinant (act r J) = -1 := by decide +kernel
  have h : determinant (exchange p).h = -1 := f p.h hp
  refine ⟨h,?_⟩
  rw [properPose, if_neg (by omega)]
  exact exchange_twice ((mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp hp)))

theorem exchange_cells (hp : p.h ∈ rotations) : (cells (exchange p)).Perm (cells p) := by
  have h := proper_cells (exchange p)
  rw [(exchange_spec hp).2] at h
  exact h.symm

private theorem exchange_move (g p : Pose) :
    composePose g (exchange p) = exchange (composePose g p) := by
  simp only [exchange,composePose,act_compose]

private theorem exchanged_contacts : ∀ r ∈ ordinary ++ exceptional,
    fullBetween (exchange root) (exchange r) = true := by
  decide +kernel

private theorem contact (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    {i j : Nat} (h : (i,j) ∈ across (exchange p) (exchange q)) : adjacent p q = true := by
  obtain ⟨v,n,w,m,a,b,_,e⟩ := (mem_across_iff _ _ _ _).mp h
  have valid : ∀ z ∈ panels.zipIdx 1, z.1.1 ∈ V ∧ z.1.2 ∈ normals := by decide +kernel
  have ok : ∀ r ∈ rotations, ∀ u ∈ normals, act (act r J) u ∈ normals := by decide +kernel
  have x := (exchange_cells hp).mem_iff.mp
    (show cell (exchange p) v ∈ cells (exchange p) from List.mem_map.mpr ⟨v,(valid _ a).1,rfl⟩)
  have y := (exchange_cells hq).mem_iff.mp
    (show cell (exchange q) w ∈ cells (exchange q) from List.mem_map.mpr ⟨w,(valid _ b).1,rfl⟩)
  rw [e] at y
  simp only [adjacent,List.any_eq_true,List.contains_iff_mem]
  exact ⟨_,x,_,ok _ hp n (valid _ a).2,y⟩

theorem GridTiling.other_hand (t : GridTiling rotations binaryBetween T) :
    GridTiling allFrames fullBetween (otherHand T) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    exact (mem_allFrames_iff _).mpr (.inr (exchange_spec (t.frame _ hp)).1)
  · intro x hx
    obtain ⟨p,hp,h⟩ := t.cover _ hx
    exact ⟨_,⟨p,hp,rfl⟩,(exchange_cells (t.frame _ hp)).mem_iff.mpr h⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne x a b
    exact t.separate p hp q hq (fun e => ne (congrArg exchange e)) x
      ((exchange_cells (t.frame _ hp)).mem_iff.mp a) ((exchange_cells (t.frame _ hq)).mem_iff.mp b)
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    have hf := t.frame _ hp
    by_cases h : adjacent p q = true
    · have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hf).1
      rw [← full_move_eq hi,exchange_move,exchange_move,inverse_left hf]
      exact exchanged_contacts _ (t.contact_in_extension hp hq (fun e => ne (congrArg exchange e)) h)
    · apply List.all_eq_true.mpr
      rintro ⟨i,j⟩ hm
      exact False.elim (h (contact hf (t.frame _ hq) hm))

theorem GridTiling.normalize_other (t : GridTiling rotations binaryBetween T) :
    normalize (otherHand T) = T := by
  funext p
  apply propext
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    rwa [(exchange_spec (t.frame q hq)).2]
  · intro h
    exact ⟨_,⟨p,h,rfl⟩,(exchange_spec (t.frame p h)).2⟩

theorem GridTiling.normalize_self (t : GridTiling rotations binaryBetween T) :
    normalize T = T := by
  have e : ∀ p, T p → properPose p = p :=
    fun p h => if_pos ((mem_rotations_iff _).mp (t.frame p h))
  funext p
  apply propext
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [e _ hq]
  · intro h
    exact ⟨p,h,e p h⟩

theorem GridTiling.distinct_hands (t : GridTiling rotations binaryBetween T) :
    otherHand T ≠ T := by
  intro h
  obtain ⟨p,hp,_⟩ := t.cover ones (by unfold Site; decide)
  have u : otherHand T (exchange p) := ⟨p,hp,rfl⟩
  rw [h] at u
  have a := (mem_rotations_iff _).mp (t.frame _ u)
  have b := (exchange_spec (t.frame _ hp)).1
  omega

/-- A full tiling can be recovered from its binary normalization and
the hand of a single tile. -/
theorem GridTiling.recover_hand (t : GridTiling allFrames fullBetween T) :
    T = normalize T ∨ T = otherHand (normalize T) := by
  obtain ⟨p,hp,_⟩ := t.cover ones (by unfold Site; decide)
  rcases (mem_allFrames_iff _).mp (t.frame _ hp) with h|h
  · left
    have u : GridTiling rotations binaryBetween T :=
      ⟨fun _ hq => (mem_rotations_iff _).mpr ((t.common_hand hq hp).trans h),
        t.cover,t.separate,t.forget_vectors.matchFaces⟩
    exact u.normalize_self.symm
  · right
    have inv : ∀ q, T q → exchange (properPose q) = q := by
      intro q hq
      have neg := (t.common_hand hq hp).trans h
      rw [properPose,if_neg (by omega)]
      exact exchange_twice (t.frame _ hq)
    funext q
    apply propext
    constructor
    · intro hq
      exact ⟨_,⟨q,hq,rfl⟩,inv _ hq⟩
    · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩
      rwa [inv r hr]

/-- There are exactly two directional decorations of a fixed registered
binary tiling, before quotienting by global motions. This does not count
binary markings on a fixed erased partition. -/
theorem two_directions (t : GridTiling rotations binaryBetween T) :
    otherHand T ≠ T ∧ ∀ S, (GridTiling allFrames fullBetween S ∧ normalize S = T) ↔
      (S = T ∨ S = otherHand T) := by
  refine ⟨t.distinct_hands,fun S => ⟨?_,?_⟩⟩
  · rintro ⟨s,h⟩
    rw [← h]
    exact s.recover_hand
  · rintro (rfl|rfl)
    · exact ⟨t.add_vectors,t.normalize_self⟩
    · exact ⟨t.other_hand,t.normalize_other⟩

end Chair.Census
