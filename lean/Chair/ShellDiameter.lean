import Chair.ShellCounts

/-! # Diameter of a level-n supertile measured between tile centers -/

namespace Chair.Census.Shells
open Chair.Dissection Chair.Rotations

private theorem step_bound : ∀ f ∈ rotations, ∀ k ∈ K,
    (act f k.d).x.natAbs ≤ 1 ∧ (act f k.d).y.natAbs ≤ 1 ∧ (act f k.d).z.natAbs ≤ 1 := by
  rw [catalogue_correct.1]
  decide +kernel

private theorem scalar {x y u v : Int} (a : Int) {d : Nat}
    (prev : (x - y).natAbs ≤ 2 * (d - 1)) (pos : 0 < d)
    (hu : u.natAbs ≤ 1) (hv : v.natAbs ≤ 1) :
    ((a + (x + x) + u) - (a + (y + y) + v)).natAbs ≤ 2 * (d * 2 - 1) := by
  omega

theorem Tower.diameter {T U : Pose → Prop} {l : List Vec} {p q r : Pose}
    (b : Tower T l U) (hp : U p) (hq : q ∈ members l p) (hr : r ∈ members l p) :
    (q.d.x - r.d.x).natAbs ≤ 2 * (2^l.length - 1) ∧
    (q.d.y - r.d.y).natAbs ≤ 2 * (2^l.length - 1) ∧
    (q.d.z - r.d.z).natAbs ≤ 2 * (2^l.length - 1) := by
  induction b generalizing q r with
  | nil t =>
    rw [List.mem_singleton.mp hq,List.mem_singleton.mp hr]
    simp
  | @step T U a l t co tail ih =>
    obtain ⟨v,hv,k,hk,rfl⟩ := (mem_step ..).mp hq
    obtain ⟨w,hw,j,hj,rfl⟩ := (mem_step ..).mp hr
    have prev := ih hp hv hw
    have f := step_bound _ (tail.legal.1.frame _ (tail.live hp hv)) _ hk
    have g := step_bound _ (tail.legal.1.frame _ (tail.live hp hw)) _ hj
    have pos : 0 < 2^l.length := Nat.pow_pos (by decide)
    simp only [child,composePose,expand,twice,add,List.length_cons,Nat.pow_succ]
    exact ⟨scalar _ prev.1 pos f.1 g.1,scalar _ prev.2.1 pos f.2.1 g.2.1,
      scalar _ prev.2.2 pos f.2.2 g.2.2⟩

end Chair.Census.Shells
