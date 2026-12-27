import Chair.Porous

/-!
# One connected component of marked contacts

Starting from A, closure under crossing marked panels reaches every
chair of the periodic packing. Two in-plane lattice generators take
one contact each. Moving to the next layer takes two.
-/

namespace Chair.Census.Porous
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def Edge (p q : Pose) : Prop :=
  p ≠ q ∧ ∃ f ∈ across p q, marked f.1 = true ∧ marked f.2 = true

private def basis (a : Vec) : Vec :=
  let i := a.x / 2
  let j := a.y / 2
  let k := a.z / 2
  ⟨-2*i+j+2*k,i-2*j+2*k,i+j+2*k⟩

private theorem spans {v : Vec} (hv : anchor v) :
    ∃ a, SameParity zero a ∧ basis a = v := by
  refine ⟨⟨2*((v.z-v.x)/3),2*((v.z-v.y)/3),2*((v.x+v.y+v.z)/6)⟩,?_⟩
  cases v
  simp only [basis,anchor,SameParity,zero,Vec.mk.injEq] at hv ⊢
  omega

private theorem in_lattice (a : Vec) : anchor (basis a) := by
  simp only [basis,anchor]
  omega

private theorem basis_step (a d : Vec) (hd : d ∈ axialSteps) :
    basis (add a d) = add (basis a) (basis d) := by
  have ev : ∀ b ∈ axialSteps, SameParity zero b := by unfold SameParity; decide
  have h := ev d hd
  simp only [SameParity,zero,basis,add,Vec.mk.injEq] at h ⊢
  omega

private def bridges : List Vec := [⟨1,1,-2⟩,⟨-1,-1,-4⟩]

set_option maxHeartbeats 8000000 in
private theorem links : ∀ d ∈ axialSteps,
    Edge A (shift (basis d) A) ∨ ∃ w ∈ bridges, anchor w ∧
      Edge A (shift w B) ∧ Edge (shift w B) (shift (basis d) A) := by
  unfold Edge
  decide +kernel

private theorem translate_edge {p q : Pose} (v : Vec) (e : Edge p q) :
    Edge (shift v p) (shift v q) := by
  have h : across (shift v p) (shift v q) = across p q :=
    across_move (g := ⟨identity,v⟩) (by change identity ∈ rotations; decide +kernel) p q
  refine ⟨fun eq => e.1 ?_,by rw [h]; exact e.2⟩
  obtain ⟨_,⟨_,_,_⟩⟩ := p
  obtain ⟨_,⟨_,_,_⟩⟩ := q
  simp [shift,add] at eq ⊢
  exact eq

/-- Every set of tiles containing A and closed under crossing marked
panels contains all tiles of the packing. -/
theorem connected (P : Pose → Prop) (start : P A)
    (step : ∀ p, tiles p → P p → ∀ q, tiles q → Edge p q → P q) :
    ∀ p, tiles p → P p := by
  have ta : tiles A := ⟨zero,by decide,A,by simp,rfl⟩
  have tb : tiles B := ⟨zero,by decide,B,by simp,rfl⟩
  have walk (a : Vec) (ha : P (shift (basis a) A)) (d : Vec) (hd : d ∈ axialSteps) :
      P (shift (basis (add a d)) A) := by
    have h := in_lattice a
    have l := (periods _ h _).mpr ta
    have r := (periods _ h _).mpr ((periods _ (in_lattice d) _).mpr ta)
    rw [basis_step a d hd,show shift (add (basis a) (basis d)) A =
      shift (basis a) (shift (basis d) A) by simp only [shift,add,Int.add_assoc]]
    rcases links d hd with e | ⟨w,_,hw,f,g⟩
    · exact step _ l ha _ r (translate_edge _ e)
    · have b := (periods _ h _).mpr ((periods _ hw _).mpr tb)
      exact step _ b (step _ l ha _ b (translate_edge _ f)) _ r (translate_edge _ g)
  have reach (v : Vec) (hv : anchor v) : P (shift v A) := by
    obtain ⟨a,he,rfl⟩ := spans hv
    exact axial_closure (P := fun x => P (shift (basis x) A)) (a := zero) walk start he
  rintro _ ⟨v,hv,p,hp,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact reach _ hv
  · let w : Vec := ⟨-1,-1,2⟩
    have hw : anchor (add v w) := by simp only [w,anchor,add] at hv ⊢; omega
    have e : Edge (shift w A) B := by unfold Edge w; decide +kernel
    have f := translate_edge v e
    rw [show shift v (shift w A) = shift (add v w) A by simp only [shift,add,Int.add_assoc]] at f
    exact step _ ((periods _ hw _).mpr ta) (reach _ hw) _ ((periods _ hv _).mpr tb) f

end Chair.Census.Porous
