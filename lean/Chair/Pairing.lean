import Chair.Completion

/-!
# From whole marked pairs to legal faces (§16)

Only the marked squares must be paired. Every such square determines
the cell opposite it. Separation fixes the owner of that cell and hence
the matching panel. Thus a partial packing cannot have a mismatch even
at a contact that was not specified in advance.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def Paired (T : Pose → Prop) : Prop :=
  ∀ p, T p → ∀ i ∈ indices, marked i = true →
    ∃ q, T q ∧ p ≠ q ∧ ∃ j, (i,j) ∈ across p q ∧ marked j = true

structure PartialChair (T : Pose → Prop) : Prop where
  present : ∃ p, T p
  frame : ∀ p, T p → p.h ∈ rotations
  separate : ∀ p, T p → ∀ q, T q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q
  paired : Paired T
  corner : CornerRule T

private theorem panel_spec : ∀ e ∈ panels.zipIdx 1,
    e.1.1 ∈ V ∧ e.1.2 ∈ normals ∧ add e.1.1 (twice e.1.2) ∉ V := by
  decide +kernel

private theorem panel_unique : ∀ e ∈ panels.zipIdx 1, ∀ f ∈ panels.zipIdx 1,
    (e.2 = f.2 ↔ e.1 = f.1) := by
  decide +kernel

private theorem opp (n m : Vec) (h : add n m = zero) : add m n = zero := by
  rw [show add m n = add n m by simp [add,Int.add_comm],h]

private theorem back {p q : Pose} {v w n m : Vec}
    (ho : add (act p.h n) (act q.h m) = zero)
    (he : cell q w = add (cell p v) (twice (act p.h n))) :
    cell p v = add (cell q w) (twice (act q.h m)) := by
  rw [he]
  generalize cell p v = x
  cases x
  simp only [zero,twice,add,Vec.mk.injEq] at ho ⊢
  omega

private theorem reverse {p q : Pose} {i j : Nat} (h : (i,j) ∈ across p q) :
    (j,i) ∈ across q p := by
  obtain ⟨v,n,w,m,a,b,ho,he⟩ := (mem_across_iff _ _ _ _).mp h
  exact (mem_across_iff _ _ _ _).mpr ⟨w,m,v,n,b,a,opp _ _ ho,back ho he⟩

variable {T : Pose → Prop} {p q : Pose} {i j : Nat}

private theorem other_cell (p : Pose) (v n : Vec) :
    cell p (add v (twice n)) = add (cell p v) (twice (act p.h n)) := by
  simp only [cell,twice,act_add]
  simp only [add,Int.add_assoc]

private theorem Paired.opposite_mark (t : Paired T)
    (frames : ∀ p, T p → p.h ∈ rotations)
    (sep : ∀ p, T p → ∀ q, T q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q)
    (hp : T p) (hq : T q)
    (h : (i,j) ∈ across p q) (hi : marked i = true) : marked j = true := by
  obtain ⟨r,hr,_,l,hl,hm⟩ := t p hp i (across_indices h).1 hi
  obtain ⟨v,n,w,m,a,b,ho,he⟩ := (mem_across_iff _ _ _ _).mp h
  obtain ⟨v',n',w',m',a',b',ho',he'⟩ := (mem_across_iff _ _ _ _).mp hl
  have e : (v,n) = (v',n') := (panel_unique _ a _ a').mp rfl
  cases e
  have eq : cell q w = cell r w' := he.trans he'.symm
  have er : q = r := by
    apply Classical.byContradiction
    intro ne
    exact sep q hq r hr ne _ (List.mem_map.mpr ⟨w,(panel_spec _ b).1,rfl⟩)
      (List.mem_map.mpr ⟨w',(panel_spec _ b').1,eq.symm⟩)
  subst r
  have ew := cell_inj (frames _ hq) eq
  have em : m = m' := by
    apply act_inj (frames _ hq)
    have e : add (act p.h n) (act q.h m) = add (act p.h n) (act q.h m') := ho.trans ho'.symm
    simp [add] at e
    change (⟨(act q.h m).x,(act q.h m).y,(act q.h m).z⟩ : Vec) = _
    rw [e.1,e.2.1,e.2.2]
  have ej : j = l := (panel_unique _ b _ b').mpr (Prod.ext ew em)
  exact ej.symm ▸ hm

/-- Pairing all marked panels forces matching on every shared face
of disjoint proper chairs, independently of coverage or the corner rule. -/
theorem Paired.packing (t : Paired T)
    (frames : ∀ p, T p → p.h ∈ rotations)
    (sep : ∀ p, T p → ∀ q, T q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q) :
    Packing T := by
  refine ⟨frames,sep,?_⟩
  intro p hp q hq _
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ h
  apply beq_iff_eq.mpr
  exact Bool.eq_iff_iff.mpr ⟨t.opposite_mark frames sep hp hq h,
    t.opposite_mark frames sep hq hp (reverse h)⟩

theorem PartialChair.packing (t : PartialChair T) : Packing T :=
  t.paired.packing t.frame t.separate

theorem Paired.guarantees (t : Paired T) : Guaranteed T initial := by
  intro p hp x hx
  unfold initial Chair.Transmission.ring at hx
  obtain ⟨⟨⟨v,n⟩,i⟩,he,hx⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hx)
  change (if marked i then some (add v (twice n)) else none) = some x at hx
  split at hx
  · rename_i hi
    cases hx
    have hidx : i ∈ indices := List.mem_map.mpr ⟨_,he,rfl⟩
    obtain ⟨q,hq,_,j,hj,_⟩ := t p hp i hidx hi
    obtain ⟨v',n',w,m,a,b,_,eq⟩ := (mem_across_iff _ _ _ _).mp hj
    have e : (v,n) = (v',n') := (panel_unique _ he _ a).mp rfl
    cases e
    rw [other_cell]
    exact ⟨q,hq,List.mem_map.mpr ⟨w,(panel_spec _ b).1,eq⟩⟩
  · contradiction

theorem PartialChair.complete (t : PartialChair T) : GridTiling rotations binaryBetween T :=
  grid_completion t.packing t.present t.paired.guarantees t.corner

private theorem panel_exists : ∀ w ∈ V, ∀ m ∈ normals, add w (twice m) ∉ V →
    ∃ j ∈ indices, ((w,m),j) ∈ panels.zipIdx 1 := by
  decide +kernel

private theorem direction : ∀ r ∈ rotations, ∀ u ∈ normals,
    ∃ m ∈ normals, add u (act r m) = zero := by decide +kernel

private theorem normal_ok : ∀ r ∈ rotations, ∀ u ∈ normals, act r u ∈ normals := by
  decide +kernel

private theorem opposite_owner {v n w : Vec} (hf : p.h ∈ rotations)
    (out : add v (twice n) ∉ V) (hw : w ∈ V)
    (e : cell q w = add (cell p v) (twice (act p.h n))) : p ≠ q := by
  rintro rfl
  have eq := cell_inj hf (e.trans (other_cell p v n).symm)
  exact out (eq ▸ hw)

/-- To pair a marked square it suffices to occupy the opposite site
and to know that any panel facing it there is marked. Separation
ensures the opposite tile exposes such a panel. -/
theorem paired_of_steps (fr : ∀ p, T p → p.h ∈ rotations)
    (sep : ∀ p, T p → ∀ q, T q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q)
    (step : ∀ p, T p → ∀ v n i, ((v,n),i) ∈ panels.zipIdx 1 → marked i = true →
      Occupied T (add (cell p v) (twice (act p.h n))) ∧
      ∀ q, T q → ∀ w m j, ((w,m),j) ∈ panels.zipIdx 1 →
        cell q w = add (cell p v) (twice (act p.h n)) →
        add (act p.h n) (act q.h m) = zero → marked j = true) : Paired T := by
  intro p hp i hi mi
  obtain ⟨⟨⟨v,n⟩,j⟩,he,hij⟩ := List.mem_map.mp hi
  change j = i at hij
  subst j
  obtain ⟨hv,hn,hnv⟩ := panel_spec _ he
  obtain ⟨⟨q,hq,hxq⟩,matchMark⟩ := step p hp v n i he mi
  obtain ⟨w,hw,ew⟩ := List.mem_map.mp hxq
  have ne := opposite_owner (fr p hp) hnv hw ew
  obtain ⟨m,hm,op⟩ := direction _ (fr q hq) _ (normal_ok _ (fr p hp) _ hn)
  have out : add w (twice m) ∉ V := by
    intro bad
    have eq := (other_cell q w m).trans (back op ew).symm
    exact sep p hp q hq ne _ (List.mem_map.mpr ⟨_,hv,rfl⟩)
      (List.mem_map.mpr ⟨_,bad,eq⟩)
  obtain ⟨j,_,hj⟩ := panel_exists _ hw _ hm out
  have h : (i,j) ∈ across p q := (mem_across_iff _ _ _ _).mpr ⟨v,n,w,m,he,hj,op,ew⟩
  exact ⟨q,hq,ne,j,h,matchMark q hq w m j hj ew op⟩

/-- In a complete grid tiling, the owner of the opposite site exposes
the required panel. This also proves the converse of the local test. -/
theorem GridTiling.paired (t : GridTiling rotations binaryBetween T) : Paired T := by
  apply paired_of_steps t.frame t.separate
  intro p hp v n i he mi
  obtain ⟨hv,hn,hnv⟩ := panel_spec _ he
  constructor
  · have hx : add v (twice n) ∈ ring := (mem_ring_iff _).mpr ⟨hnv,v,hv,n,hn,rfl⟩
    rw [← other_cell]
    exact t.cover _ (ring_site (t.frame p hp) hx)
  · intro q hq w m j hj ew op
    have ne := opposite_owner (t.frame p hp) hnv (panel_spec _ hj).1 ew
    have h : (i,j) ∈ across p q := (mem_across_iff _ _ _ _).mpr ⟨v,n,w,m,he,hj,op,ew⟩
    have eq : marked i = marked j :=
      beq_iff_eq.mp (List.all_eq_true.mp (t.matchFaces _ hp _ hq ne) _ h)
    exact eq.symm.trans mi

/-- A characterization with neither global coverage nor a separate
matching assumption on blank faces in the left-hand predicate. -/
theorem local_iff_grid :
    PartialChair T ↔ GridTiling rotations binaryBetween T := by
  refine ⟨PartialChair.complete,fun t => ?_⟩
  obtain ⟨p,hp,_⟩ := t.cover ones (by unfold Site; decide)
  exact ⟨⟨p,hp⟩,t.frame,t.separate,t.paired,fun x hx _ => t.cover x hx⟩

end Chair.Census
