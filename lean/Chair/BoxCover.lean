import Chair.SpaceDefs
import Chair.OrderField

/-!
# A closed member of a finite cover reaches the corner (§16)

First shrink the positive open box at the origin to exclude each
closed member missing the origin. Next, if a member fails to cover
the remaining box, pass to an open subbox avoiding that member.
A finite cover must leave some member containing a whole subbox.
This argument allows points on any number of cube boundaries.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u v
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable {α : Type v}

omit [Field R] [LawfulOrderLT R] [OrderedRing R] in
private theorem upper {x a b : R} (ha : x < a) (hb : x < b) :
    ∃ r, x < r ∧ r ≤ a ∧ r ≤ b := by
  rcases le_total (a := a) (b := b) with e | e
  · exact ⟨a,ha,le_refl _,e⟩
  · exact ⟨b,hb,e,le_refl _⟩

omit [Field R] [LawfulOrderLT R] [OrderedRing R] in
private theorem lower {x a b : R} (ha : a < x) (hb : b < x) :
    ∃ r, r < x ∧ a ≤ r ∧ b ≤ r := by
  rcases le_total (a := a) (b := b) with e | e
  · exact ⟨b,hb,e,le_refl _⟩
  · exact ⟨a,ha,le_refl _,e⟩

private theorem keep_origin (C : α → Ray R → Prop) (L : List α)
    (closed : ∀ i ∈ L, Closed (C i)) :
    ∃ h : Ray R, (∀ j, 0 < h j ∧ h j ≤ 1) ∧
      ∀ y, Box origin h y → ∀ i ∈ L, C i y → C i origin := by
  induction L with
  | nil =>
    exact ⟨fun _ => 1,fun _ => ⟨OrderedRing.zero_lt_one,le_refl _⟩,by simp⟩
  | cons i L ih =>
    obtain ⟨ci,cl⟩ := List.forall_mem_cons.mp closed
    obtain ⟨h,hh,keep⟩ := ih cl
    by_cases hi : C i origin
    · exact ⟨h,hh,fun y hy => List.forall_mem_cons.mpr ⟨fun _ => hi,keep y hy⟩⟩
    obtain ⟨a,b,ho,avoid⟩ := ci origin hi
    have both (j) := upper (hh j).1 (ho j).2
    let r : Ray R := fun j => Classical.choose (both j)
    have hr (j) : 0 < r j ∧ r j ≤ h j ∧ r j ≤ b j := Classical.choose_spec (both j)
    refine ⟨r,fun j => ⟨(hr j).1,le_trans (hr j).2.1 (hh j).2⟩,?_⟩
    intro y hy
    have inside : Box a b y := fun j =>
      ⟨lt_trans (ho j).1 (hy j).1,lt_of_lt_of_le (hy j).2 (hr j).2.2⟩
    have old : Box origin h y := fun j =>
      ⟨(hy j).1,lt_of_lt_of_le (hy j).2 (hr j).2.1⟩
    exact List.forall_mem_cons.mpr ⟨fun h' => False.elim (avoid y inside h'),keep y old⟩

omit [Field R] [OrderedRing R] in
private theorem intersection {l h a b y : Ray R} (hy : Box l h y) (hab : Box a b y) :
    ∃ left right, Box left right y ∧
      ∀ z, Box left right z → Box l h z ∧ Box a b z := by
  have lo (j) := lower (hy j).1 (hab j).1
  have hi (j) := upper (hy j).2 (hab j).2
  let left : Ray R := fun j => Classical.choose (lo j)
  let right : Ray R := fun j => Classical.choose (hi j)
  have hl (j) : left j < y j ∧ l j ≤ left j ∧ a j ≤ left j := Classical.choose_spec (lo j)
  have hr (j) : y j < right j ∧ right j ≤ h j ∧ right j ≤ b j := Classical.choose_spec (hi j)
  refine ⟨left,right,fun j => ⟨(hl j).1,(hr j).1⟩,?_⟩
  intro z hz
  exact ⟨fun j => ⟨lt_of_le_of_lt (hl j).2.1 (hz j).1,lt_of_lt_of_le (hz j).2 (hr j).2.1⟩,
    fun j => ⟨lt_of_le_of_lt (hl j).2.2 (hz j).1,lt_of_lt_of_le (hz j).2 (hr j).2.2⟩⟩

omit [OrderedRing R] in
private theorem subbox (C : α → Ray R → Prop) (L : List α)
    (closed : ∀ i ∈ L, Closed (C i)) {l h u : Ray R} (inside : Box l h u)
    (pos : ∀ y, Box l h y → ∀ j, 0 < y j)
    (cover : ∀ y, Box l h y → ∃ i ∈ L, C i y) :
    ∃ i ∈ L, InteriorPositive (C i) ∧ ∃ y, Box l h y ∧ C i y := by
  induction L generalizing l h u with
  | nil =>
    obtain ⟨_,h',_⟩ := cover u inside
    contradiction
  | cons i L ih =>
    obtain ⟨ci,cl⟩ := List.forall_mem_cons.mp closed
    by_cases good : ∀ y, Box l h y → C i y
    · exact ⟨i,List.mem_cons_self,⟨l,u,h,fun j => ⟨pos u inside j,inside j⟩,good⟩,u,inside,good u inside⟩
    obtain ⟨y,hy⟩ := Classical.not_forall.mp good
    obtain ⟨inBox,out⟩ := Classical.not_imp.mp hy
    obtain ⟨a,b,hab,avoid⟩ := ci y out
    obtain ⟨left,right,center,sub⟩ := intersection inBox hab
    have next : ∀ z, Box left right z → ∃ k ∈ L, C k z := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := sub z hz
      obtain ⟨k,hk,kz⟩ := cover z h₁
      rcases List.mem_cons.mp hk with rfl | hk
      · exact False.elim (avoid z h₂ kz)
      · exact ⟨k,hk,kz⟩
    obtain ⟨k,hk,hp,z,hz,kz⟩ := ih cl center (fun z hz => pos z (sub z hz).1) next
    exact ⟨k,List.mem_cons_of_mem i hk,hp,z,(sub z hz).1,kz⟩

/-- One closed member reaches the origin and contains a whole open box
about a strictly positive point. No generic direction is assumed. -/
theorem finite_box_cover (C : α → Ray R → Prop) (L : List α)
    (closed : ∀ i ∈ L, Closed (C i))
    (cover : ∀ x : Ray R, PositiveUnit x → ∃ i ∈ L, C i x) :
    ∃ i ∈ L, C i origin ∧ InteriorPositive (C i) := by
  obtain ⟨h,hh,keep⟩ := keep_origin C L closed
  have core (j) := field_laws.between _ _ (hh j).1
  let u : Ray R := fun j => Classical.choose (core j)
  have inside : Box origin h u := fun j => Classical.choose_spec (core j)
  have unit (y) (hy : Box origin h y) : PositiveUnit y :=
    fun j => ⟨(hy j).1,lt_of_lt_of_le (hy j).2 (hh j).2⟩
  obtain ⟨i,hi,box,y,hy,cy⟩ :=
    subbox C L closed inside (fun _ hy j => (hy j).1) (fun y hy => cover y (unit y hy))
  exact ⟨i,hi,keep y hy i hi cy,box⟩

end Chair.Spatial
