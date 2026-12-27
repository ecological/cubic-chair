import Chair.Reject
import Chair.Neighbor

/-!
# Completeness of the owner tables (§4)

For a doubled center x and a particular local occupied cell v, the equation
x = 2d + Rv determines d. There are only seven choices of v per frame.
For each case the certificate either exhibits a conflict with the root,
or gives an entry in the supplied list of owners. Extra entries cannot
invalidate the upper bound.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

private theorem reverse_panel {p q : Pose} {i j : Nat} (h : (i,j) ∈ across p q) :
    (j,i) ∈ across q p := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,e⟩ := List.mem_filterMap.mp hm
  split at e
  · rename_i hc
    cases e
    refine List.mem_flatMap.mpr ⟨b,hb,List.mem_filterMap.mpr ⟨a,ha,?_⟩⟩
    apply if_pos
    refine ⟨hc.1.symm,?_⟩
    have hn := hc.2
    simp only [add,Vec.mk.injEq] at hn ⊢
    omega
  · contradiction

private theorem full_symm (p q : Pose) (h : fullBetween p q = true) :
    fullBetween q p = true := by
  simp only [fullBetween, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rintro ⟨i,j⟩ hh
  obtain ⟨hd,he⟩ := h _ (reverse_panel hh)
  refine ⟨hd.symm,?_⟩
  simp only [add, Vec.mk.injEq] at he ⊢
  omega

private theorem binary_symm (p q : Pose) (h : binaryBetween p q = true) :
    binaryBetween q p = true := by
  simp only [binaryBetween, List.all_eq_true, beq_iff_eq] at h ⊢
  rintro ⟨i,j⟩ hh
  exact (h _ (reverse_panel hh)).symm

/-- Solve for the center. Only values that really map v to x need be covered. -/
def poseAt (x h v : Vec) : Pose :=
  let w := sub x (act h v)
  ⟨h,⟨w.x / 2, w.y / 2, w.z / 2⟩⟩

theorem poseAt_cell (p : Pose) (v : Vec) : poseAt (cell p v) p.h v = p := by
  obtain ⟨h,⟨a,b,c⟩⟩ := p
  simp only [poseAt,cell,sub,twice,add,Pose.mk.injEq,Vec.mk.injEq]
  refine ⟨trivial,?_,?_,?_⟩ <;> omega

/-- One base-2048 digit per proposal. A digit below 1024 is a root
conflict hint. Larger digits name an owner by zero-based index. -/
def screen (reject : List Pose → Pose → Nat → Bool) (owners : List Pose) :
    List Pose → Nat → Bool
  | [], n => n == 0
  | p :: ps, n =>
    let k := n % 2048
    (if k < 1024 then reject [root] p k else owners[k-1024]? == some p) &&
      screen reject owners ps (n / 2048)

private theorem screen_sound {reject : List Pose → Pose → Nat → Bool}
    {owners ps : List Pose} {n : Nat} {p : Pose}
    (hc : screen reject owners ps n = true) (hm : p ∈ ps)
    (hs : ∀ k, reject [root] p k = false) : p ∈ owners := by
  induction ps generalizing n with
  | nil => contradiction
  | cons q qs ih =>
    rw [screen] at hc
    obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp hc
    rcases List.mem_cons.mp hm with rfl|hm
    · split at h
      · simp [hs] at h
      · exact List.mem_of_getElem? (beq_iff_eq.mp h)
    · exact ih ht hm

def proposals (fs : List Vec) (x : Vec) : List Pose :=
  fs.flatMap fun r => V.map (poseAt x r)

private theorem include_owner {x : Vec} {p : Pose} {fs : List Vec}
    (hf : p.h ∈ fs) (hx : x ∈ cells p) : p ∈ proposals fs x := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨v,hv,poseAt_cell p v⟩⟩

theorem screen_full {x : Vec} {owners : List Pose} {n : Nat}
    (hc : screen rejectFull owners (proposals allFrames x) n = true) :
    ∀ p ∈ fullPool, x ∈ cells p → p ∈ owners := by
  intro p hp hx
  obtain ⟨hd,hn,hm⟩ := (mem_fullPool_iff p).mp hp
  have hf := (mem_allFrames_iff _).mpr hd
  have ht := (Bool.and_eq_true_iff.mp ((touchesRoot_iff p).mpr hn)).1
  apply screen_sound hc (include_owner hf hx)
  intro k
  apply rejectFull_safe
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  change fullBetween root p = true at hm
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ht,hm⟩,full_symm root p hm⟩

theorem screen_binary {x : Vec} {owners : List Pose} {n : Nat}
    (hc : screen rejectBinary owners (proposals rotations x) n = true) :
    ∀ p ∈ binaryPool, x ∈ cells p → p ∈ owners := by
  intro p hp hx
  obtain ⟨hd,hn,hm⟩ := (mem_binaryPool_iff p).mp hp
  have hf := (mem_rotations_iff _).mpr hd
  have ht := (Bool.and_eq_true_iff.mp ((touchesRoot_iff p).mpr hn)).1
  apply screen_sound hc (include_owner hf hx)
  intro k
  apply rejectBinary_safe
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ht,hm⟩,binary_symm root p hm⟩

end Chair.Census
