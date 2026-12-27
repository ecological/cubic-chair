import Chair.PorousDefs

/-!
# Pairing every marked panel of the periodic packing

For each of the two representatives, six marked contacts are with
translates of the same representative and two with the other one.
We verify the witnesses on that finite patch, then translate both ends
of each contact by the same lattice vector.
-/

namespace Chair.Census.Porous
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

private def neighbors (p : Pose) : List (Vec × Pose) :=
  [(⟨-2,1,1⟩,p), (⟨-1,-1,2⟩,p), (⟨-1,2,-1⟩,p),
   (⟨1,-2,1⟩,p), (⟨1,1,-2⟩,p), (⟨2,-1,-1⟩,p)] ++
  if p = A then [(⟨-1,-1,-4⟩,B), (⟨1,1,-2⟩,B)]
  else [(⟨1,1,4⟩,A), (⟨-1,-1,2⟩,A)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem contacts : ∀ p ∈ [A,B], ∀ i ∈ indices, marked i = true →
    ∃ e ∈ neighbors p, anchor e.1 ∧ e.2 ∈ [A,B] ∧ p ≠ shift e.1 e.2 ∧
      ∃ f ∈ across p (shift e.1 e.2), f.1 = i ∧ marked f.2 = true := by
  decide +kernel

private theorem shift_inj (v : Vec) {p q : Pose} (e : shift v p = shift v q) : p = q := by
  cases p
  cases q
  simp [shift,add] at e
  exact Pose.mk.injEq _ _ _ _ |>.mpr ⟨e.1, Vec.mk.injEq _ _ _ _ _ _ |>.mpr e.2⟩

private theorem shift_across (v : Vec) (p q : Pose) :
    across (shift v p) (shift v q) = across p q :=
  across_move (g := ⟨identity,v⟩) (by change identity ∈ rotations; decide +kernel) p q

theorem paired : Paired tiles := by
  rintro _ ⟨v,hv,p,hp,rfl⟩ i hi hm
  obtain ⟨⟨w,q⟩,_,hw,hq,ne,⟨k,j⟩,hk,he,hj⟩ := contacts p hp i hi hm
  change k = i at he
  subst k
  refine ⟨shift v (shift w q), ⟨add v w,?_,q,hq,?_⟩,fun e => ne (shift_inj v e),j,?_,hj⟩
  · change anchor w at hw
    simp only [anchor,add] at hv hw ⊢
    constructor <;> omega
  · simp only [shift,add,Int.add_assoc]
  · rw [shift_across]
    exact hk

end Chair.Census.Porous
