import Chair.PartialGrid
import Chair.GapStats
import Chair.ParentGrid

/-!
# Grid completion from two local geometric conditions (§17)

A packing can begin with any nonempty selection of compatible chairs.
Assume that all its marked exterior cells are occupied and that the
three-axis corner rule holds. The finite exclusions, applied in each
tile's frame, then force coverage of the whole grid.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {p : Pose} {D E : List Vec}

private theorem preimage_normal : ∀ r ∈ rotations, ∀ n ∈ normals,
    ∃ m ∈ normals, act r m = n := by decide +kernel

private theorem shift_cell (p : Pose) (x n : Vec) :
    cell p (add x (twice n)) = add (cell p x) (twice (act p.h n)) := by
  simp only [cell,twice,act_add]
  simp only [add,Int.add_assoc]

private theorem back_cell (p : Pose) (x n : Vec) :
    cell p (sub x (twice n)) = sub (cell p x) (twice (act p.h n)) := by
  have e := shift_cell p (sub x (twice n)) n
  rw [show add (sub x (twice n)) (twice n) = x by simp [add,sub]] at e
  generalize cell p (sub x (twice n)) = u at e ⊢
  cases u
  have he := congrArg Vec.x e
  have hf := congrArg Vec.y e
  have hg := congrArg Vec.z e
  simp only [sub,add,Vec.mk.injEq] at he hf hg ⊢
  omega

theorem ring_site {x : Vec} (hf : p.h ∈ rotations) (hx : x ∈ ring) :
    Site (cell p x) := by
  have good : ∀ r ∈ rotations, ∀ y ∈ ring, Site (act r y) := by
    unfold Site
    decide +kernel
  have he := good p.h hf x hx
  simp only [Site, cell,twice,add] at he ⊢
  omega

/-- If no centered triple can be absent, the corner rule fills the site.
Transport the two ends of the triple as well as its middle. -/
private theorem fill_middle (corner : CornerRule T) (hf : p.h ∈ rotations)
    {x : Vec} (hx : x ∈ ring)
    (meet : ∀ m ∈ normals, ¬ (∀ y ∈ triple x m, ¬ Occupied (around T p) y)) :
    Occupied T (cell p x) := by
  by_cases h : Occupied T (cell p x)
  · exact h
  apply corner _ (ring_site hf hx)
  intro n hn
  obtain ⟨m,hm,rfl⟩ := preimage_normal _ hf n hn
  apply Classical.byContradiction
  intro hn'
  apply meet m hm
  intro y hy
  simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at hy
  rw [occupied_local hf]
  rcases hy with rfl|rfl|rfl
  · exact h
  · rw [shift_cell]
    exact fun ha => hn' (.inl ha)
  · rw [back_cell]
    exact fun ha => hn' (.inr ha)

/-- The tested owners are precisely actual registered neighbors in this
argument. Every such owner transports the current guarantees to its own
frame, which is why the pruning rule is sound. -/
theorem Packing.advance (t : Packing T) (corner : CornerRule T) (hD : D ⊆ ring)
    (hE : E ⊆ ring) (check : Pass D E) (h : Guaranteed T D) : Guaranteed T E := by
  intro p hp x hx
  obtain ⟨u,hr⟩ := t.recenter hp
  have hf := t.frame p hp
  have g := h.localize hf
  obtain ⟨A,subT,own,pool,compat⟩ := u.owners hr hD g
  apply fill_middle corner hf (hE hx)
  intro n hn empty
  have avoid (q : Pose) (hq : around T p q) (y : Vec) (hy : y ∈ V ++ D) :
      cell q y ∉ triple x n := fun hit => empty _ hit (g.including_tile q hq y hy)
  have rootAvoid (y : Vec) (hy : y ∈ V ++ D) : y ∉ triple x n := by
    have eq : cell root y = y := by simp [root,cell,act,coord,twice,add]
    exact eq ▸ avoid root hr y hy
  exact check x hx n hn rootAvoid A own pool compat (fun q hq => avoid q (subT q hq))

theorem Packing.complete_ring (t : Packing T) (corner : CornerRule T)
    (h : Guaranteed T initial) : Guaranteed T ring := by
  have hi : ∀ x ∈ initial, x ∈ ring := by decide +kernel
  have hm : middle ⊆ ring := fun {_} h => (List.mem_filter.mp h).1
  exact t.advance corner hm (fun _ h => h) pass_two
    (t.advance corner (fun {_} hx => hi _ hx) hm pass_one h)

theorem Packing.neighbor (t : Packing T) (g : Guaranteed T ring)
    (x : Vec) (hx : Occupied T x) (d : Vec) (hd : d ∈ axialSteps) :
    Occupied T (add x d) := by
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
  obtain ⟨m,hm,rfl⟩ := preimage_normal _ (t.frame _ hp) n hn
  rw [← shift_cell]
  apply g.including_tile p hp
  by_cases h : add v (twice m) ∈ V
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ ((mem_ring_iff _).mpr ⟨h,v,hv,m,hm,rfl⟩)

/-- No global coverage is assumed. The nonempty registered part alone
fills every odd triple under the two local rules. -/
theorem grid_completion (t : Packing T) (nonempty : ∃ p, T p)
    (marks : Guaranteed T initial) (corner : CornerRule T) :
    GridTiling rotations binaryBetween T := by
  obtain ⟨p,hp⟩ := nonempty
  have hv : (⟨-1,-1,-1⟩ : Vec) ∈ V := by decide +kernel
  have hx : cell p ⟨-1,-1,-1⟩ ∈ cells p := List.mem_map.mpr ⟨_,hv,rfl⟩
  have hs := site_of_mem (t.frame _ hp) hx
  have step := t.neighbor (t.complete_ring corner marks)
  refine ⟨t.frame,?_,t.separate,t.matchFaces⟩
  intro y hy
  apply axial_closure step (show Occupied T _ from ⟨p,hp,hx⟩)
  unfold Site at hs hy
  unfold SameParity
  omega

end Chair.Census
