import Chair.Signed
import Chair.ContactClosure

/-!
# One substitution step restricts all binary contacts (§5)

Every child pair consists of siblings or lies in two distinct parent
groups. In the second case a face contact projects to a parent contact.
Apply the reversal census to those parents, then the finite seam test.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {p q : Pose}

/-- A directed contact in any proper binary grid tiling occurs in
the retained shell census after normalizing its first tile. -/
theorem GridTiling.relative_retained (t : GridTiling rotations binaryBetween T)
    (hp : T p) (hq : T q) (ne : p ≠ q) (h : adjacent p q = true) :
    relative p q ∈ used (retained binaryShells) := by
  have hf := t.frame p hp
  have eq : composePose p (relative p q) = q := undo_pose hf q
  obtain ⟨u,hr⟩ := t.around_root hp
  have hx : around T p (relative p q) := ⟨q,hq,rfl⟩
  have no : root ≠ relative p q := fun e => ne ((compose_root hf).symm.trans
    ((congrArg (composePose p) e).trans eq))
  have sep := u.separate root hr _ hx no
  have ha : adjacent root (relative p q) = true := by
    apply adjacent_unmove hf
    rw [compose_root hf,eq]
    exact h
  rw [show cells root = V by decide +kernel] at sep
  simp only [adjacent,List.any_eq_true,List.contains_iff_mem,show cells root = V by decide +kernel] at ha
  obtain ⟨s,hs,hm⟩ := u.retained_shell hr
  exact List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨s,hs,(hm _).mpr ⟨hx,sep,ha⟩⟩)

private theorem child_shift (a : Vec) (p k : Pose) :
    composePose (expand a p) k = composePose ⟨identity,a⟩ (inflate p k) := by
  rw [inflate,← pose_assoc]
  have e : composePose ⟨identity,a⟩ (expand zero p) = expand a p := by
    simp [composePose,expand,act,coord,identity,zero,add]
  rw [e]

private theorem in_parent (t : GridTiling rotations binaryBetween T)
    {a : Vec} (co : ∀ c, GroupAt T c → SameParity a c.d)
    (hp : T p) : ∃ b, Parent T a b ∧ ∃ k ∈ K,
      composePose ⟨identity,a⟩ (inflate b k) = p := by
  obtain ⟨c,hc,⟨k,hk,e⟩,_⟩ := t.unique_group hp
  obtain ⟨b,rfl⟩ := expand_of_parity (co c hc)
  exact ⟨b,hc,k,hk,(child_shift a b k).symm.trans e⟩

theorem GridTiling.contact_in_extension (t : GridTiling rotations binaryBetween T)
    (hp : T p) (hq : T q) (ne : p ≠ q) (h : adjacent p q = true) :
    relative p q ∈ ordinary ++ exceptional := by
  obtain ⟨a,co⟩ := t.common_parity
  obtain ⟨b,hb,k,hk,rfl⟩ := in_parent t co hp
  obtain ⟨c,hc,l,hl,rfl⟩ := in_parent t co hq
  have u := t.parent_grid co
  have fb := u.frame b hb
  have fk := (mem_rotations_iff _).mpr (proper_frames k hk).2
  have fg : (⟨identity,a⟩ : Pose).h ∈ rotations := by
    change identity ∈ rotations
    decide +kernel
  have step := adjacent_unmove fg h
  have f : (inflate b k).h ∈ rotations := rotation_product _ fb _ fk
  rw [relative_move fg f]
  have hf : (expand zero b).h ∈ rotations := fb
  by_cases e : b = c
  · subst c
    have d : k ≠ l := by rintro rfl; exact ne rfl
    rw [inflate,inflate,relative_move hf fk]
    exact List.mem_append_left _ (sibling_closed k hk l hl d (adjacent_unmove hf step))
  · have proj := (inflate_pair fb (u.frame c hc) (u.separate b hb c hc e) hk hl).2 step
    have hr := u.relative_retained hb hc e proj
    rw [← inflate_relative fb c l] at step ⊢
    change relative (composePose (expand zero b) k) _ ∈ _
    rw [relative_move hf fk]
    exact retained_seam_closed _ hr k hk l hl (adjacent_unmove hf step)

/-- Directions on a binary tiling in its proper representatives can be
recovered just by placing the full table on the same poses. -/
theorem GridTiling.add_vectors (t : GridTiling rotations binaryBetween T) :
    GridTiling allFrames fullBetween T := by
  refine ⟨fun r hr => (mem_allFrames_iff _).mpr
    (.inl ((mem_rotations_iff _).mp (t.frame r hr))),t.cover,t.separate,?_⟩
  intro p hp q hq ne
  have hf := t.frame p hp
  by_cases h : adjacent p q = true
  · have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hf).1
    rw [← full_move_eq hi,inverse_left hf,fullBetween_root]
    rcases List.mem_append.mp (t.contact_in_extension hp hq ne h) with ho|he
    · exact (ordinary_check.2.2 _ ho).2.1
    · exact (exception_check _ he).2.1
  · apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ hm
    exact False.elim (h (adjacent_of_across hf hm))

/-- The same unmarked registered partitions occur under the two rules.
The forward direction converts all poses to their proper representatives.
The reverse direction simply erases the tangent vectors. -/
theorem same_partitions (P : List Vec → Prop) :
    (∃ T, GridTiling allFrames binaryBetween T ∧
      ∀ xs, P xs ↔ ∃ p, T p ∧ (cells p).Perm xs) ↔
    (∃ T, GridTiling allFrames fullBetween T ∧
      ∀ xs, P xs ↔ ∃ p, T p ∧ (cells p).Perm xs) := by
  constructor
  · rintro ⟨T,t,h⟩
    exact ⟨normalize T,t.normalize_binary.add_vectors,
      fun xs => (h xs).trans (normalize_partition T xs).symm⟩
  · rintro ⟨T,t,h⟩
    exact ⟨T,t.forget_vectors,h⟩

end Chair.Census
