import Chair.SignedMoves

/-!
# Attaining the symmetry bounds at the seed (§6)

Compare two levels by their marked poses or, after erasure, by the
center and the direction of the missing corner. For each of the 48
possible parent frames the child data can be computed at the origin.
Translating those data and applying the result at every parent proves
the symmetry of every level and hence of the infinite union.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

/-- Signed coordinate frames preserving the third axis as a line. -/
def seedFrames := allFrames.filter fun r => r.z.natAbs == 3

private def turn (r : Vec) := composePose ⟨r,zero⟩
private def bare (p : Pose) := (p.d,act p.h ones)
private def childData {α} (f : Pose → α) (r : Vec) := K.map fun k => f (turn r k)

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem seed_frame_counts : seedFrames.Nodup ∧ seedFrames.length = 16 ∧
    (seedFrames.filter fun r => determinant r == 1).length = 8 := by
  decide +kernel

private theorem base_marked : ∀ r ∈ seedFrames,
    (seed.map (properPose ∘ turn r)).Perm (seed.map properPose) := by
  decide +kernel

private theorem base_bare : ∀ r ∈ allFrames,
    (seed.map (bare ∘ turn r)).Perm (seed.map bare) := by
  decide +kernel

private theorem marked_step : ∀ r ∈ allFrames,
    (childData properPose r).Perm (childData properPose (properPose ⟨r,zero⟩).h) := by
  decide +kernel

/-- The seed pose at a sign triple has that missing-corner direction.
It gives a common representative for frames with the same missing corner. -/
private theorem bare_step : ∀ r ∈ allFrames,
    let s := (seedPose (act r ones)).h
    (V.map (act r)).Perm (V.map (act s)) ∧
      (childData bare r).Perm (childData bare s) := by
  decide +kernel

set_option maxRecDepth 1000
set_option maxHeartbeats 500000

private theorem all_of_rot {r : Vec} (h : r ∈ rotations) : r ∈ allFrames :=
  (mem_allFrames_iff r).mpr (.inl ((mem_rotations_iff r).mp h))

private def shift (d : Vec) (p : Pose) : Pose := ⟨p.h,add d p.d⟩

private theorem translated (p k : Pose) :
    inflate p k = shift (twice p.d) (turn p.h k) := by
  simp [inflate, composePose, shift, turn, expand, add, zero]

private theorem translate_marked (p : Pose) :
    (K.map (properPose ∘ inflate p)) =
    (childData properPose p.h).map (shift (twice p.d)) := by
  rw [childData,List.map_map]
  apply List.map_inj_left.mpr
  intro k _
  simp only [Function.comp_apply,translated,properPose,shift]
  split <;> rfl

private theorem translate_bare (p : Pose) :
    (K.map (bare ∘ inflate p)) =
    (childData bare p.h).map (fun z => (add (twice p.d) z.1,z.2)) := by
  rw [childData,List.map_map]
  apply List.map_inj_left.mpr
  intro k _
  simp only [Function.comp_apply,translated,bare,shift]

private theorem bare_cells {p q : Pose} (hp : p.h ∈ allFrames) (hq : q.h ∈ allFrames)
    (h : bare p = bare q) : (cells p).Perm (cells q) := by
  obtain ⟨hd,he⟩ := Prod.mk.inj h
  have s := (bare_step _ hp).1
  rw [he] at s
  have pair := s.trans (bare_step _ hq).1.symm
  unfold cells cell
  rw [hd]
  simpa only [List.map_map,Function.comp_def] using pair.map (add (twice q.d))

private theorem proper_axis (p : Pose) :
    (properPose ⟨p.h,zero⟩).h = (properPose p).h := by
  unfold properPose
  split <;> rfl

private theorem children_marked {p q : Pose} (hp : p.h ∈ allFrames) (hq : q.h ∈ allFrames)
    (h : properPose p = properPose q) :
    (K.map (properPose ∘ inflate p)).Perm (K.map (properPose ∘ inflate q)) := by
  have hd := (proper_center p).symm.trans ((congrArg Pose.d h).trans (proper_center q))
  have s := marked_step _ hp
  rw [proper_axis,h,← proper_axis q] at s
  rw [translate_marked,translate_marked,hd]
  exact (s.trans (marked_step _ hq).symm).map _

private theorem children_bare {p q : Pose} (hp : p.h ∈ allFrames) (hq : q.h ∈ allFrames)
    (h : bare p = bare q) :
    (K.map (bare ∘ inflate p)).Perm (K.map (bare ∘ inflate q)) := by
  obtain ⟨hd,he⟩ := Prod.mk.inj h
  have s := (bare_step _ hp).2
  rw [he] at s
  rw [translate_bare,translate_bare,hd]
  exact (s.trans (bare_step _ hq).2.symm).map _

private theorem turn_inflate (r : Vec) (p k : Pose) :
    turn r (inflate p k) = inflate (turn r p) k := by
  rw [turn,inflate,← pose_assoc]
  have e : composePose ⟨r,zero⟩ (expand zero p) = expand zero (turn r p) := by
    simp only [expand,composePose,twice,turn,act_add,act_zero]
    simp [add,zero]
  rw [e]
  rfl

/-- A seed symmetry that preserves the subdivision of equal parent data
preserves all iterates. Both directions are needed for the infinite union. -/
private theorem level_invariant {α : Type} (f : Pose → α) {r : Vec} (hr : r ∈ allFrames)
    (base : (seed.map (f ∘ turn r)).Perm (seed.map f))
    (step : ∀ {p q : Pose}, p.h ∈ allFrames → q.h ∈ allFrames → f p = f q →
      (K.map (f ∘ inflate p)).Perm (K.map (f ∘ inflate q)))
    (i : Nat) (z : α) :
    (∃ p ∈ level i, f (turn r p) = z) ↔ (∃ q ∈ level i, f q = z) := by
  induction i generalizing z with
  | zero =>
    simpa only [List.mem_map,level,Function.comp_apply] using (base.mem_iff (a := z))
  | succ i ih =>
    have sub (p q : Pose) (hp : p ∈ level i) (hq : q ∈ level i) (e : f (turn r p) = f q) :
        (∃ k ∈ K, f (turn r (inflate p k)) = z) ↔ (∃ k ∈ K, f (inflate q k) = z) := by
      have hf : (turn r p).h ∈ allFrames :=
        signed_product _ hr _ (all_of_rot (level_frame i p hp))
      have s := step hf (all_of_rot (level_frame i q hq)) e
      simpa only [List.mem_map, Function.comp_apply,turn_inflate] using (s.mem_iff (a := z))
    rw [level]
    constructor
    · rintro ⟨a,ha,e⟩
      obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,hq,eq⟩ := (ih _).mp ⟨p,hp,rfl⟩
      obtain ⟨l,hl,he⟩ := (sub p q hp hq eq.symm).mp ⟨k,hk,e⟩
      exact ⟨_,List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨l,hl,rfl⟩⟩,he⟩
    · rintro ⟨b,hb,e⟩
      obtain ⟨q,hq,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
      obtain ⟨p,hp,eq⟩ := (ih _).mpr ⟨q,hq,rfl⟩
      obtain ⟨l,hl,he⟩ := (sub p q hp hq eq).mpr ⟨k,hk,e⟩
      exact ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨l,hl,rfl⟩⟩,he⟩

private theorem canonical {p : Pose} (hp : limitTiling p) : properPose p = p :=
  if_pos ((mem_rotations_iff _).mp (limit_frame hp))

theorem marked_seed_symmetry {r : Vec} (hr : r ∈ seedFrames) :
    MarkedSym limitTiling ⟨r,zero⟩ := by
  have hf := (List.mem_filter.mp hr).1
  have sym := level_invariant properPose hf (base_marked r hr) children_marked
  refine ⟨hf,?_⟩
  intro p
  constructor
  · rintro ⟨i,hp⟩
    obtain ⟨q,hq,he⟩ := (sym i p).mpr ⟨p,hp,canonical ⟨i,hp⟩⟩
    exact ⟨q,⟨i,hq⟩,he⟩
  · rintro ⟨q,⟨i,hq⟩,he⟩
    obtain ⟨u,hu,e⟩ := (sym i p).mp ⟨q,hq,he⟩
    rw [canonical ⟨i,hu⟩] at e
    exact ⟨i,e ▸ hu⟩

theorem bare_seed_symmetry {r : Vec} (hr : r ∈ allFrames) :
    BareSym limitTiling ⟨r,zero⟩ := by
  have sym := level_invariant bare hr (base_bare r hr) children_bare
  have hf : (⟨r,zero⟩ : Pose).h ∈ allFrames := hr
  have matched {i : Nat} {p q : Pose} (hp : p ∈ level i) (hq : q ∈ level i)
      (e : bare (turn r p) = bare q) :
      (cells q).Perm ((cells p).map (cell ⟨r,zero⟩)) := by
    have f : (turn r p).h ∈ allFrames :=
      signed_product _ hr _ (all_of_rot (level_frame i p hp))
    apply (bare_cells (all_of_rot (level_frame i q hq)) f e.symm).trans
    simp only [turn,cells,List.map_map,Function.comp_def,funext (compose_cell ⟨r,zero⟩ p)]
    exact .refl _
  refine ⟨hf,fun xs => ⟨?_,?_⟩⟩
  · rintro ⟨p,⟨i,hp⟩,eq⟩
    obtain ⟨q,hq,e⟩ := (sym i _).mp ⟨p,hp,rfl⟩
    exact ⟨q,⟨i,hq⟩,(matched hp hq e.symm).trans (eq.map _)⟩
  · rintro ⟨q,⟨i,hq⟩,eq⟩
    obtain ⟨p,hp,e⟩ := (sym i _).mpr ⟨q,hq,rfl⟩
    have he := ((matched hp hq e).symm.trans eq).map (cell (inversePose ⟨r,zero⟩))
    refine ⟨p,⟨i,hp⟩,?_⟩
    simpa [List.map_map, Function.comp_def, signed_undo hf] using he

/-- The same infinite tiling witnesses all three lower bounds. -/
theorem seed_symmetries :
    (∃ rs : List Vec, rs.Nodup ∧ rs.length = 16 ∧
      (rs.filter fun r => determinant r == 1).length = 8 ∧
      ∀ r ∈ rs, MarkedSym limitTiling ⟨r,zero⟩) ∧
    (∀ r ∈ allFrames, BareSym limitTiling ⟨r,zero⟩) :=
  ⟨⟨seedFrames,seed_frame_counts.1,seed_frame_counts.2.1,seed_frame_counts.2.2,
      fun _ => marked_seed_symmetry⟩,fun _ => bare_seed_symmetry⟩

end Chair.Census
