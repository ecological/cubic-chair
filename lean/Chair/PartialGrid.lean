import Chair.GapDefs
import Chair.Grouping

/-!
# A partially occupied grid (§§16–17)

T describes just those chairs known to lie on the chosen grid, using
proper representatives. Packing has no coverage hypothesis. The two
additional local conditions express the output needed from the geometric
marked-square and corner arguments.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def Occupied (T : Pose → Prop) (x : Vec) : Prop := ∃ p, T p ∧ x ∈ cells p

structure Packing (T : Pose → Prop) : Prop where
  frame : ∀ p, T p → p.h ∈ rotations
  separate : ∀ p, T p → ∀ q, T q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q
  matchFaces : ∀ p, T p → ∀ q, T q → p ≠ q → binaryBetween p q = true

def Guaranteed (T : Pose → Prop) (D : List Vec) : Prop :=
  ∀ p, T p → ∀ y ∈ D, Occupied T (cell p y)

/-- At least one occupied face neighbor on each axis suffices to fill a cell. -/
def CornerRule (T : Pose → Prop) : Prop :=
  ∀ x, Site x → (∀ n ∈ normals, Occupied T (add x (twice n)) ∨
    Occupied T (sub x (twice n))) → Occupied T x

variable {T : Pose → Prop} {p q : Pose} {x : Vec} {D : List Vec}

theorem Packing.recenter (t : Packing T) (hp : T p) :
    Packing (around T p) ∧ around T p root := by
  have hf := t.frame _ hp
  have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hf).1
  refine ⟨⟨?_,?_,?_⟩,p,hp,inverse_left hf⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact rotation_product _ hi _ (t.frame _ hq)
  · rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩ ne _ hx hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hy
    rw [compose_cell,compose_cell] at e
    exact t.separate r hr s hs (fun he => ne (congrArg _ he)) _
      (List.mem_map.mpr ⟨u,hu,rfl⟩) (List.mem_map.mpr ⟨v,hv,cell_inj hi e⟩)
  · rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩ ne
    exact move_binary hi (t.matchFaces r hr s hs (fun he => ne (congrArg _ he)))

theorem occupied_local (hf : p.h ∈ rotations) :
    Occupied (around T p) x ↔ Occupied T (cell p x) := by
  constructor
  · rintro ⟨q,hq,hx⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,around_original hf hq,List.mem_map.mpr ⟨v,hv,compose_cell p q v⟩⟩
  · rintro ⟨q,hq,hx⟩
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hx
    refine ⟨_,⟨q,hq,rfl⟩,List.mem_map.mpr ⟨v,hv,cell_inj hf ?_⟩⟩
    rw [← compose_cell,undo_pose hf]
    exact e

theorem Guaranteed.localize (h : Guaranteed T D) (hf : p.h ∈ rotations) :
    Guaranteed (around T p) D := by
  intro r hr z hz
  rw [occupied_local hf,← compose_cell]
  exact h _ (around_original hf hr) z hz

theorem Guaranteed.including_tile (h : Guaranteed T D) :
    Guaranteed T (V ++ D) := by
  intro r hr y hy
  rcases List.mem_append.mp hy with hv|hd
  · exact ⟨r,hr,List.mem_map.mpr ⟨y,hv,rfl⟩⟩
  · exact h r hr y hd

/-- Every guaranteed part of the ring has compatible owners in the binary pool. -/
theorem Packing.owners (t : Packing T) (hr : T root) (hD : D ⊆ ring)
    (h : Guaranteed T D) :
    ∃ A : Pose → Prop, (∀ p, A p → T p) ∧ (∀ x ∈ D, ∃ p, A p ∧ x ∈ cells p) ∧
      (∀ p, A p → p ∈ binaryPool) ∧
      (∀ p, A p → ∀ q, A q → p ≠ q → compatible binaryBetween p q = true) := by
  let A := fun p => T p ∧ p ∈ binaryPool
  refine ⟨A,fun _ h => h.1,?_,fun _ h => h.2,?_⟩
  · intro x hx
    have e : cell root x = x := by simp [cell,root,act,coord,add,twice]
    have ho := h root hr x hx
    rw [e] at ho
    obtain ⟨r,ht,hm⟩ := ho
    obtain ⟨hv,v,hv',n,hn,he⟩ := (mem_ring_iff _).mp (hD hx)
    have hv0 : cells root = V := by decide +kernel
    have ne : root ≠ r := by rintro rfl; rw [hv0] at hm; exact hv hm
    have sep := t.separate root hr r ht ne
    rw [hv0] at sep
    exact ⟨r,⟨ht,(mem_binaryPool_iff r).mpr ⟨(mem_rotations_iff _).mp (t.frame r ht),
      ⟨sep,v,hv',n,hn,he.symm ▸ hm⟩,t.matchFaces _ hr _ ht ne⟩⟩,hm⟩
  · intro r hr' s hs ne
    have hd := t.separate r hr'.1 s hs.1 ne
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,t.matchFaces _ hr'.1 _ hs.1 ne⟩,
      t.matchFaces _ hs.1 _ hr'.1 ne.symm⟩
    simpa [disjoint] using hd

end Chair.Census
