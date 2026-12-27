import Chair.CoreParity

/-!
# Detecting tile centers after erasing the markings

A period must carry each whole seven-cell tile to a tile, with no
requirement on how its frame is labelled. Two opposite occupied corners
span the full bounding box. Their images determine the translated center.
The cells in this file use doubled coordinates, the tile centers do not.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def UnmarkedPeriod (T : Pose → Prop) (v : Vec) : Prop :=
  ∀ xs : List Vec, (∃ p, T p ∧ (cells p).Perm xs) ↔
    ∃ q, T q ∧ (cells q).Perm (xs.map (add (twice v)))

private def first : Vec := ⟨1,1,-1⟩
private def second : Vec := ⟨-1,-1,1⟩

private def Spans (x y : Int) : Prop := (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1)
private def Bounded (x : Int) : Prop := -1 ≤ x ∧ x ≤ 1

private theorem box_facts : ∀ r ∈ rotations,
    (Spans (act r first).x (act r second).x ∧
     Spans (act r first).y (act r second).y ∧
     Spans (act r first).z (act r second).z) ∧
    ∀ w ∈ V, Bounded (act r w).x ∧ Bounded (act r w).y ∧ Bounded (act r w).z := by
  unfold Spans Bounded
  decide +kernel

private theorem midpoint {a b x y u w t : Int}
    (span : Spans a b) (bu : Bounded u) (bw : Bounded w)
    (e : y+y+u = t+(x+x+a)) (f : y+y+w = t+(x+x+b)) :
    y+y = x+x+t := by
  unfold Spans at span
  unfold Bounded at bu bw
  omega

/-- Even containment suffices to recover the displacement of the center. -/
theorem displacement_of_containment {p q : Pose} {v : Vec}
    (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    (h : (cells p).map (add v) ⊆ cells q) : twice q.d = add (twice p.d) v := by
  have transfer (s : Vec) (hs : s ∈ V) : ∃ w ∈ V, cell q w = add v (cell p s) :=
    List.mem_map.mp (h (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,rfl⟩))
  obtain ⟨u,hu,eu⟩ := transfer first (by decide)
  obtain ⟨w,hw,ew⟩ := transfer second (by decide)
  obtain ⟨sx,sy,sz⟩ := (box_facts _ hp).1
  obtain ⟨ux,uy,uz⟩ := (box_facts _ hq).2 _ hu
  obtain ⟨wx,wy,wz⟩ := (box_facts _ hq).2 _ hw
  simp only [cell,twice,add,Vec.mk.injEq] at eu ew
  simp only [twice,add,Vec.mk.injEq]
  exact ⟨midpoint sx ux wx eu.1 ew.1, midpoint sy uy wy eu.2.1 ew.2.1,
         midpoint sz uz wz eu.2.2 ew.2.2⟩

theorem center_of_containment {p q : Pose} {v : Vec}
    (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    (h : (cells p).map (add (twice v)) ⊆ cells q) : q.d = add p.d v := by
  have e := displacement_of_containment hp hq h
  change (⟨q.d.x,q.d.y,q.d.z⟩ : Vec) = _
  simp only [twice,add,Vec.mk.injEq] at e ⊢
  omega

private theorem shift_back (xs : List Vec) (v : Vec) :
    (xs.map (fun x => sub x (twice v))).map (add (twice v)) = xs := by
  have e : add (twice v) ∘ (fun x => sub x (twice v)) = id := by
    funext x
    cases x
    simp only [Function.comp_apply, id_eq, sub, add, Vec.mk.injEq]
    omega
  rw [List.map_map,e,List.map_id]

variable {T : Pose → Prop} {v : Vec}

/-- An arbitrary shift of the partition in doubled coordinates necessarily
arises from a period in integral grid units. One tile suffices to see this. -/
theorem GridTiling.integral_shift (t : GridTiling rotations binaryBetween T)
    (h : ∀ xs : List Vec, (∃ p, T p ∧ (cells p).Perm xs) ↔
      ∃ q, T q ∧ (cells q).Perm (xs.map (add v))) :
    ∃ u, v = twice u ∧ UnmarkedPeriod T u := by
  obtain ⟨p,hp,_⟩ := t.cover ones (by unfold Site; decide)
  obtain ⟨q,hq,eq⟩ := (h (cells p)).mp ⟨p,hp,.refl _⟩
  have e := displacement_of_containment (v := v) (t.frame _ hp) (t.frame _ hq)
    (fun _ hx => eq.mem_iff.mpr hx)
  have he : v = twice (sub q.d p.d) := by
    change (⟨v.x,v.y,v.z⟩ : Vec) = _
    simp only [twice,add,sub,Vec.mk.injEq] at e ⊢
    omega
  rw [he] at h
  exact ⟨_,he,h⟩

theorem GridTiling.center_of_unmarked (t : GridTiling rotations binaryBetween T)
    (h : UnmarkedPeriod T v) : ∀ x, HasCenter T x ↔ HasCenter T (add x v) := by
  intro x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,hq,eq⟩ := (h (cells p)).mp ⟨p,hp,.refl _⟩
    exact ⟨q,hq,center_of_containment (t.frame _ hp) (t.frame _ hq)
      (fun _ hx => eq.mem_iff.mpr hx)⟩
  · rintro ⟨q,hq,hd⟩
    obtain ⟨p,hp,eq⟩ := (h ((cells q).map (fun x => sub x (twice v)))).mpr
      ⟨q,hq,by rw [shift_back]⟩
    have shifted := eq.map (add (twice v))
    rw [shift_back] at shifted
    have e := center_of_containment (v := v) (t.frame _ hp) (t.frame _ hq)
      (fun _ hx => shifted.mem_iff.mp hx)
    refine ⟨p,hp,?_⟩
    have cancel := e.symm.trans hd
    simp [add] at cancel
    change (⟨p.d.x,p.d.y,p.d.z⟩ : Vec) = _
    rw [cancel.1,cancel.2.1,cancel.2.2]

end Chair.Census
