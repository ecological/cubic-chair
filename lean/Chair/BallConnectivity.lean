import Chair.BallSteps

/-! Face paths from every small cube of the polycube to the final cube. -/
namespace Chair.BallSteps

def sharesFace (a b : Cell) : Bool :=
  (a.x - b.x).natAbs + (a.y - b.y).natAbs + (a.z - b.z).natAbs == 1

inductive FacePath (L : List Cell) : Cell → Cell → Prop where
  | here {a} : a ∈ L → FacePath L a a
  | step {a b c} : a ∈ L → sharesFace a b → FacePath L b c → FacePath L a c

private def joined (last : Cell) : List Cell → Bool
  | [] => true
  | a :: t => (last :: t).any (sharesFace a) && joined last t

private theorem paths {L : List Cell} {last : Cell} (t : List Cell)
    (ok : joined last t) (mem : ∀ a ∈ last :: t, a ∈ L) :
    ∀ a ∈ last :: t, FacePath L a last := by
  induction t with
  | nil =>
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact .here (mem _ ha)
  | cons x t ih =>
    obtain ⟨link,rem⟩ := Bool.and_eq_true_iff.mp ok
    have tail := ih rem (fun b hb => mem b (by simp at hb ⊢; grind))
    intro a ha
    by_cases h : a = x
    · subst a
      obtain ⟨b,hb,f⟩ := List.any_eq_true.mp link
      exact .step (mem _ ha) f (tail b hb)
    · exact tail a (by simp at ha ⊢; grind)

set_option maxHeartbeats 4000000 in
theorem paper_connected : ∀ a ∈ paper, FacePath paper a lastCube := by
  have e : paper.Perm (lastCube :: certificate.map Prod.fst) := by decide +kernel
  exact fun a ha => paths (last := lastCube) (t := certificate.map Prod.fst)
    (L := paper) (by decide +kernel) (fun _ => e.mem_iff.mpr) a (e.mem_iff.mp ha)

end Chair.BallSteps
