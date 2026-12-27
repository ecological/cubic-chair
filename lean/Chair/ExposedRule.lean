import Chair.RectangleRule
import Chair.NoExtras

/-!
# Matching only the exposed faces (§16)

A point in the relative interior of an exposed face belongs to no other
piece of its chair. A point in the relative interior of an internal seam
has a neighborhood covered by the two pieces of the same chair. These
facts let us extend the binary colors to every cube face by assigning
the same dummy color to all seams.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Panels
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Compare only the prescribed panels of two different chairs. -/
def ExposedRule (H : Cube R → Prop) : Prop :=
  ∀ s : Cube R, ∀ a, H a → ∀ a', H a' → a ≠ a' →
    ∀ v k b i, ((v,down k b),i) ∈ panels.zipIdx 1 →
    ∀ w j d l, ((w,down j d),l) ∈ panels.zipIdx 1 →
    SharedPatch (toSeed s (part a v)) k b (toSeed s (part a' w)) j d →
    marked i = marked l

private theorem panel_info : ∀ e ∈ panels.zipIdx 1,
    e.1.1 ∈ V ∧ ∀ f ∈ panels.zipIdx 1, e.1 = f.1 → e.2 = f.2 := by
  decide +kernel

private theorem free_side : ∀ e ∈ panels.zipIdx 1, ∀ k b, e.1.2 = down k b →
    ∀ w ∈ V, e.1.1 ≠ w → ∃ t,
      (component e.1.1 t = -1 ∧ component w t ≠ -1 ∧ (t ≠ k ∨ b = false)) ∨
      (component e.1.1 t ≠ -1 ∧ component w t = -1 ∧ (t ≠ k ∨ b = true)) := by
  decide +kernel

private theorem face_options : ∀ v ∈ V, ∀ k b,
    (∃ i ∈ indices, ((v,down k b),i) ∈ panels.zipIdx 1) ∨
    ∃ w ∈ V, (∀ t, t ≠ k → component v t = component w t) ∧
      (component v k = -1 ↔ b = true) ∧ (component w k = -1 ↔ b = false) := by
  decide +kernel

private theorem face_contains {c : Cube R} {k : Fin 3} {b : Bool} {x : Ray R}
    (h : FaceInterior c k b x) : c.contains x := by
  intro t
  by_cases e : t = k
  · rw [e,h.1]
    have one : (0:R) < 1 := OrderedRing.zero_lt_one
    split <;> grind
  exact ⟨le_of_lt (h.2 t e).1,le_of_lt (h.2 t e).2⟩

private theorem own_piece {a : Cube R} {v w : Vec} {k : Fin 3} {b : Bool} {i : Nat}
    {x : Ray R} (hv : ((v,down k b),i) ∈ panels.zipIdx 1) (hw : w ∈ V)
    (hx : FaceInterior (part a v) k b x) (hy : (part a w).contains x) : v = w := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨t,h⟩ := free_side _ hv k b rfl w hw ne
  change (component v t = -1 ∧ component w t ≠ -1 ∧ (t ≠ k ∨ b = false)) ∨
    (component v t ≠ -1 ∧ component w t = -1 ∧ (t ≠ k ∨ b = true)) at h
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  have y := hy t
  by_cases e : t = k
  · subst t
    have z := hx.1
    simp only [Cube.coord,part] at z y
    grind
  have z := hx.2 t e
  simp only [Cube.coord,part] at z y
  grind

private theorem seam_near {a : Cube R} {v w : Vec} {k : Fin 3} {b : Bool} {x : Ray R}
    (hx : FaceInterior (part a v) k b x)
    (eq : ∀ t, t ≠ k → component v t = component w t)
    (e : component v k = -1 ↔ b = true) (f : component w k = -1 ↔ b = false) :
    Near (fun y => (part a v).contains y ∨ (part a w).contains y) x := by
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  have zero : a.coord x k = 0 := by
    have z := hx.1
    simp only [part,Cube.coord] at z ⊢
    cases b <;> grind
  let P := fun t (y : Ray R) => if t = k then -1 < a.coord y k ∧ a.coord y k < 1
    else 0 < (part a v).coord y t ∧ (part a v).coord y t < 1
  have n (t) : Near (P t) x := by
    unfold P
    by_cases et : t = k
    · simp only [et,if_true]
      exact coord_box (by grind) (by grind)
    simp only [if_neg et]
    exact coord_box (hx.2 t et).1 (hx.2 t et).2
  obtain ⟨l,h,mid,sub⟩ := (n 0).inter ((n 1).inter (n 2))
  refine ⟨l,h,mid,?_⟩
  intro y hy
  have all (t : Fin 3) : P t y := by
    have z := sub y hy
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) t with rfl|rfl|rfl
    · exact z.1
    · exact z.2.1
    · exact z.2.2
  have top := all k
  simp only [P,if_true] at top
  have side : (0 ≤ (part a v).coord y k ∧ (part a v).coord y k ≤ 1) ∨
      (0 ≤ (part a w).coord y k ∧ (part a w).coord y k ≤ 1) := by
    simp only [Cube.coord,part] at top ⊢
    cases b <;> grind
  rcases side with h|h
  · left
    intro t
    by_cases et : t = k
    · exact et.symm ▸ h
    have z := all t
    simp only [P,if_neg et] at z
    exact ⟨le_of_lt z.1,le_of_lt z.2⟩
  · right
    intro t
    by_cases et : t = k
    · exact et.symm ▸ h
    have z := all t
    simp only [P,if_neg et,Cube.coord,part,eq t et] at z
    exact ⟨le_of_lt z.1,le_of_lt z.2⟩

variable {H : Cube R → Prop} {a a' : Cube R} {v w : Vec} {k j : Fin 3} {b d : Bool}

private theorem outside_panel (sep : Separated H) (ha : H a) (ha' : H a') (ne : a ≠ a')
    (hv : v ∈ V) (hw : w ∈ V) {x : Ray R} (hx : FaceInterior (part a v) k b x)
    (hy : (part a' w).contains x) : ∃ i, ((v,down k b),i) ∈ panels.zipIdx 1 := by
  rcases face_options _ hv k b with ⟨i,_,hi⟩ | ⟨u,hu,eq,e,f⟩
  · exact ⟨i,hi⟩
  obtain ⟨l,h,mid,sub⟩ := seam_near hx eq e f
  obtain ⟨y,inside,box⟩ := inside_in_box _ hy mid
  obtain ⟨_,_,m,s⟩ := inside_near inside
  have bad (t) (ht : t ∈ V) (hit : (part a t).contains y) : False := by
    obtain ⟨z,hz,kz⟩ := inside_in_box _ hit m
    exact ne (sep _ ha _ ha' t ht w hw z hz (s _ kz)).1
  exact ((sub _ box).elim (bad v hv) (bad u hu)).elim

private theorem patch_point {s c c' : Cube R}
    (p : SharedPatch (toSeed s c) k b (toSeed s c') j d) :
    ∃ x, FaceInterior c k b x ∧ FaceInterior c' j d x := by
  obtain ⟨_,y,_,mid,f⟩ := p
  have h := f _ mid
  simp only [FaceInterior,toSeed_coord] at h
  exact ⟨_,h⟩

private def Painted (H : Cube R → Prop) (s c : Cube R) (k : Fin 3) (b : Bool) : Prop :=
  ∃ a, H a ∧ ∃ v i, ((v,down k b),i) ∈ panels.zipIdx 1 ∧
    toSeed s (part a v) = c ∧ marked i = true

private theorem color_across (sep : Separated H) (h : ExposedRule H)
    {s c c' : Cube R} (hc' : seedFamily s (Parts H) c') (ne : c ≠ c')
    (patch : SharedPatch c k b c' j d) (ink : Painted H s c k b) : Painted H s c' j d := by
  obtain ⟨a,ha,v,i,hi,rfl,red⟩ := ink
  obtain ⟨_,⟨a',ha',w,hw,rfl⟩,rfl⟩ := hc'
  obtain ⟨x,hx,hy⟩ := patch_point patch
  have diff : a ≠ a' := by
    rintro rfl
    obtain rfl := own_piece hi hw hx (face_contains hy)
    exact ne rfl
  obtain ⟨l,hl⟩ := outside_panel sep ha' ha diff.symm hw (panel_info _ hi).1 hy (face_contains hx)
  exact ⟨a',ha',w,l,hl,rfl,(h s a ha a' ha' diff v k b i hi w j d l hl patch).symm.trans red⟩

theorem ExposedRule.rectangles (sep : Separated H) (h : ExposedRule H) :
    RectangleRule H := by
  classical
  intro s
  refine ⟨fun c k b => decide (Painted H s c k b),?_,?_⟩
  · intro c hc c' hc' ne k b j d patch
    have rev : SharedPatch c' j d c k b := by
      obtain ⟨l,x,r,mid,f⟩ := patch
      exact ⟨l,x,r,mid,fun y hy => (f _ hy).symm⟩
    exact congrArg (fun p : Prop => decide p) (propext
      ⟨color_across sep h hc' ne patch,color_across sep h hc ne.symm rev⟩)
  · intro a ha v k b i hi
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨a',ha',w,l,hl,eq,mark⟩
      obtain ⟨x,inside⟩ := (toSeed s (part a v)).inhabited_inside
      have same : (toSeed s (part a' w)).inside x := by rw [eq]; exact inside
      rw [Cube.inside,toSeed_coord] at inside same
      obtain ⟨rfl,rfl⟩ := sep a ha a' ha' v (panel_info _ hi).1 w (panel_info _ hl).1
        _ inside same
      have e : i = l := (panel_info _ hi).2 _ hl rfl
      exact e.symm ▸ mark
    · exact fun red => ⟨a,ha,v,i,hi,rfl,red⟩

end Chair.Spatial
