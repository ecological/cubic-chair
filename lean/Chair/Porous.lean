import Chair.PorousCells
import Chair.PorousPairs

/-!
# Why pairing alone does not complete a partial grid

The packing repeats in three independent directions. All marked
squares are paired and all contacts are legal, yet four of the
eighteen classes of sites are vacant. Every vacancy has just two
vacant neighbors, in perpendicular directions. Thus every vacancy
violates the corner rule. The packing is not a tiling.
-/

namespace Chair.Census.Porous
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

theorem packing : Packing tiles := paired.packing frames separate

theorem periods (v : Vec) (hv : anchor v) (p : Pose) :
    tiles (shift v p) ↔ tiles p := by
  constructor
  · rintro ⟨w,hw,q,hq,e⟩
    refine ⟨sub w v,?_,q,hq,?_⟩
    · simp only [anchor,sub] at hv hw ⊢
      omega
    · obtain ⟨r,⟨x,y,z⟩⟩ := p
      simp only [shift,add,sub,Pose.mk.injEq,Vec.mk.injEq] at e ⊢
      exact ⟨e.1,by omega,by omega,by omega⟩
  · rintro ⟨w,hw,q,hq,rfl⟩
    refine ⟨add v w,?_,q,hq,?_⟩
    · simp only [anchor,add] at hv hw ⊢
      omega
    · simp only [shift,add,Int.add_assoc]

theorem periodic : ∀ v ∈ [⟨6,0,0⟩,⟨0,6,0⟩,⟨0,0,6⟩], ∀ p, tiles (shift v p) ↔ tiles p :=
  fun v hv => periods v
    ((show ∀ w ∈ [⟨6,0,0⟩,⟨0,6,0⟩,⟨0,0,6⟩], anchor w by decide +kernel) v hv)

def step (k : Key) (n : Vec) : Key :=
  ((k.1 + 2*(n.x - n.y)) % 6, (k.2 + 2*(n.x + n.y + n.z)) % 12)

private theorem step_key (x n : Vec) : key (add x (twice n)) = step (key x) n := by
  simp only [key,step,add,twice,Prod.mk.injEq]
  omega

private theorem neighbor_status (x n : Vec) (hx : Site x) :
    Occupied tiles (add x (twice n)) ↔ step (key x) n ∉ vacancies := by
  have hy : Site (add x (twice n)) := by
    simp only [Site,add,twice] at hx ⊢
    omega
  rw [occupied_iff _ hy,step_key]

private theorem gap_steps : ∀ k ∈ vacancies,
    (∃ a ∈ normals, ∃ b ∈ normals, dot a b = 0 ∧
      ∀ n ∈ normals, step k n ∈ vacancies ↔ n = a ∨ n = b) ∧
    (∀ n ∈ normals, step k n ∉ vacancies ∨ step k (sub zero n) ∉ vacancies) := by
  decide +kernel

/-- All holes have exactly two perpendicular vacant face neighbors.
At least one face neighbor along every axis is occupied. -/
theorem every_hole {x : Vec} (hx : Site x) (hole : ¬ Occupied tiles x) :
    (∃ a ∈ normals, ∃ b ∈ normals, dot a b = 0 ∧
      ∀ n ∈ normals, ¬ Occupied tiles (add x (twice n)) ↔ n = a ∨ n = b) ∧
    (∀ n ∈ normals, Occupied tiles (add x (twice n)) ∨ Occupied tiles (sub x (twice n))) := by
  have hk : key x ∈ vacancies := Classical.byContradiction (fun h => hole ((occupied_iff x hx).mpr h))
  obtain ⟨⟨a,ha,b,hb,hab,h⟩,fill⟩ := gap_steps _ hk
  refine ⟨⟨a,ha,b,hb,hab,?_⟩,?_⟩
  · intro n hn
    simp only [neighbor_status _ _ hx,Decidable.not_not]
    exact h _ hn
  · intro n hn
    have e : sub x (twice n) = add x (twice (sub zero n)) := by
      simp only [sub,twice,add,zero,Vec.mk.injEq]
      omega
    rw [e,neighbor_status _ _ hx,neighbor_status _ _ hx]
    exact fill _ hn

theorem missing : Site ⟨-3,-1,-1⟩ ∧ ¬ Occupied tiles ⟨-3,-1,-1⟩ := by
  have hx : Site ⟨-3,-1,-1⟩ := by unfold Site; decide
  exact ⟨hx,fun h => (occupied_iff _ hx).mp h (by decide +kernel)⟩

/-- Witness against dropping the corner condition from local_iff_grid. -/
theorem counterexample :
    (∃ p, tiles p) ∧ Packing tiles ∧ Paired tiles ∧
    (∃ v, v ≠ zero ∧ ∀ p, tiles (shift v p) ↔ tiles p) ∧
    ¬ CornerRule tiles ∧ ¬ GridTiling rotations binaryBetween tiles := by
  refine ⟨⟨_,zero,by decide,A,by simp,rfl⟩,packing,paired,
    ⟨⟨6,0,0⟩,by decide,periods _ (by decide)⟩,?_,?_⟩
  · intro h
    exact missing.2 (h _ missing.1 (every_hole missing.1 missing.2).2)
  · intro h
    exact missing.2 (h.cover _ missing.1)

end Chair.Census.Porous
