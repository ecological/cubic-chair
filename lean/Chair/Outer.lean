import Chair.LemmaOne
import Chair.Axial
import Chair.Parity
import Chair.LocalGroup

/-!
# Outer tiles form one parity class (§5)

Normalize at an arbitrary tile to apply Lemma 1. The owner of an outer
tile's missing cell is diagonally displaced and hence cannot itself be
outer. The argument only requires a parity class to be occupied when
there is an outer tile in it.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {p : Pose} {a : Vec}

theorem GridTiling.shell_at (t : GridTiling rotations binaryBetween T) (hp : T p) :
    ∃ s, Classified s ∧ ∀ r, r ∈ s ↔ around T p r ∧ FaceNeighbor r :=
  (t.around_root hp).1.binary_classification (t.around_root hp).2

theorem GridTiling.outer_step (t : GridTiling rotations binaryBetween T)
    (x : Vec) (ho : OuterAt T x) (d : Vec) (hd : d ∈ axialSteps) :
    OuterAt T (add x d) := by
  obtain ⟨p,hp,rfl⟩ := ho.1
  obtain ⟨_,hc,hm⟩ := t.shell_at hp
  exact outer_step_of_shell t hp hc hm ho d hd

theorem GridTiling.outer_class (t : GridTiling rotations binaryBetween T)
    (ha : OuterAt T a) (b : Vec) : OuterAt T b ↔ SameParity a b := by
  have h : rotations ⊆ allFrames :=
    fun {r} hr => (mem_allFrames_iff r).mpr (.inl ((mem_rotations_iff r).mp hr))
  exact t.axial_class h (fun _ ho => ho.1) t.outer_step ha b

theorem diagonal_odd : ∀ h ∈ rotations, (act h ones).x % 2 = 1 := by
  decide +kernel

theorem GridTiling.outer_hole (t : GridTiling rotations binaryBetween T)
    (hp : T p) (ho : OuterAt T p.d) :
    ∃ c, T c ∧ ¬ OuterAt T c.d ∧ cell p ones ∈ cells c ∧
      c.d = add p.d (act p.h ones) := by
  obtain ⟨_,hs,hm⟩ := t.shell_at hp
  obtain ⟨t',hr⟩ := t.around_root hp
  obtain ⟨q,hq,hx,hd,_⟩ := t'.hole_owner hr hs hm
  have hf := t.frame p hp
  have e : (composePose p q).d = add p.d (act p.h ones) := by rw [composePose,hd]
  refine ⟨_,around_original hf hq,?_,?_,e⟩
  · intro hout
    have h := ((t.outer_class ho _).mp hout).1
    simp only [e,add] at h
    have he := diagonal_odd _ hf
    omega
  · obtain ⟨v,hv,he⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨v,hv,by rw [compose_cell,he]⟩

end Chair.Census
