import Chair.PorousDefs

/-!
# Four vacant site classes in a periodic packing

Use odd triples for doubled cell centers. Two sites have the same key
exactly when they differ by twice a lattice anchor. Of the 18 classes,
the two chairs represent 14 without repetition. The remaining four
have exactly two vacant face neighbors each.
-/

namespace Chair.Census.Porous
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

abbrev Key := Int × Int
def key (x : Vec) : Key := ((x.x - x.y) % 6, (x.x + x.y + x.z) % 12)
def classes : List Key :=
  ([0,2,4] : List Int).flatMap fun r => [1,3,5,7,9,11].map (fun s => (r,s))
def vacancies : List Key := [(2,7),(2,9),(4,7),(4,9)]
def recipients : List Key := (cells A ++ cells B).map key

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem class_counts :
    classes.Nodup ∧ classes.length = 18 ∧ recipients.length = 14 ∧ vacancies.length = 4 ∧
    (recipients ++ vacancies).Perm classes := by decide +kernel

private theorem shift_key (x v : Vec) (h : anchor v) :
    key (add (twice v) x) = key x := by
  simp only [anchor,key,add,twice,Prod.mk.injEq] at h ⊢
  omega

theorem same_class {x y : Vec} (hx : Site x) (hy : Site y) :
    key x = key y ↔ ∃ v, anchor v ∧ add (twice v) y = x := by
  constructor
  · intro h
    refine ⟨⟨(x.x-y.x)/2,(x.y-y.y)/2,(x.z-y.z)/2⟩,?_⟩
    cases x
    cases y
    simp only [Site,key,anchor,add,twice,Vec.mk.injEq,Prod.mk.injEq] at hx hy h ⊢
    omega
  · rintro ⟨v,hv,rfl⟩
    exact shift_key _ _ hv

theorem site_classes (x : Vec) (hx : Site x) : key x ∈ classes := by
  have l : (x.x-x.y)%6 ∈ ([0,2,4] : List Int) := by
    simp only [Site,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    omega
  have r : (x.x+x.y+x.z)%12 ∈ ([1,3,5,7,9,11] : List Int) := by
    simp only [Site,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    omega
  exact List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr ⟨_,r,rfl⟩⟩

theorem all_classes : ∀ k ∈ classes, ∃ x ∈ (cells A ++ cells B ++
    [⟨-3,1,-3⟩,⟨-3,1,-1⟩,⟨-3,-1,-1⟩,⟨-3,-1,1⟩]), Site x ∧ key x = k := by
  unfold Site
  decide +kernel

private theorem cells_shift (v : Vec) (p : Pose) :
    cells (shift v p) = (cells p).map (add (twice v)) := by
  rw [cells,cells,List.map_map]
  apply List.map_inj_left.mpr
  intro x _
  simp only [Function.comp_apply,cell,shift,add,twice,Vec.mk.injEq]
  omega

theorem frames : ∀ p, tiles p → p.h ∈ rotations := by
  rintro _ ⟨_,_,p,hp,rfl⟩
  exact (show ∀ q ∈ [A,B], q.h ∈ rotations by decide +kernel) p hp

private theorem unique_key : ∀ p ∈ [A,B], ∀ x ∈ cells p, ∀ q ∈ [A,B], ∀ y ∈ cells q,
    key x = key y → p = q ∧ x = y := by decide +kernel

theorem separate : ∀ p, tiles p → ∀ q, tiles q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q := by
  rintro _ ⟨v,hv,p,hp,rfl⟩ _ ⟨w,hw,q,hq,rfl⟩ ne x hx hy
  rw [cells_shift] at hx hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,e⟩ := List.mem_map.mp hy
  have ke := (shift_key a v hv).symm.trans ((congrArg key e.symm).trans (shift_key b w hw))
  obtain ⟨rfl,rfl⟩ := unique_key p hp a ha q hq b hb ke
  have ew : w = v := by
    cases w
    cases v
    simp only [twice,add,Vec.mk.injEq] at e ⊢
    omega
  exact ne (ew ▸ rfl)

/-- A site is empty exactly in the four specified classes. -/
theorem occupied_iff (x : Vec) (hx : Site x) :
    Occupied tiles x ↔ key x ∉ vacancies := by
  have allowed : ∀ k ∈ classes, k ∉ vacancies ↔ k ∈ recipients := by decide +kernel
  rw [allowed _ (site_classes x hx)]
  constructor
  · rintro ⟨_,⟨v,hv,p,hp,rfl⟩,h⟩
    rw [cells_shift] at h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [shift_key y v hv]
    apply List.mem_map.mpr
    refine ⟨y,List.mem_append.mpr ?_,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact .inl hy
    · exact .inr hy
  · intro h
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h
    have hs : ∀ z ∈ cells A ++ cells B, Site z := by unfold Site; decide +kernel
    obtain ⟨v,hv,eq⟩ := (same_class hx (hs _ hy)).mp e.symm
    have tile (q : Pose) (hq : q ∈ [A,B]) (mem : y ∈ cells q) : Occupied tiles x := by
      refine ⟨_,⟨v,hv,q,hq,rfl⟩,?_⟩
      rw [cells_shift]
      exact List.mem_map.mpr ⟨_,mem,eq⟩
    rcases List.mem_append.mp hy with h|h
    · exact tile A (by simp) h
    · exact tile B (by simp) h

end Chair.Census.Porous
