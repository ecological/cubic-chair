import Chair.FacePatch
import Chair.PlaneCover
import Chair.Corner

/-!
# A marked square with two perpendicular guards has a whole partner

Take the protected corner as origin, the marked square as the base of
the positive unit cube and the marked side facing up. The opposite
cube is selected by finite coverage. One flat face on this cube crosses
an open part of the reference square. If that cube extended sideways
over a blank guard it would put the very same marked face on the blank
square. A guard formed by a wall excludes the extension by disjointness.

Only coincidences on projected open rectangles enter the color test.
Both faces internal to a single tile may be given the same dummy label.
No global alignment of the planar family is assumed.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

abbrev Paint (R : Type u) [Field R] := Cube R → Fin 3 → Bool → Bool

/-- Two cubes with a patch of common face in the chosen plane.
An open box projects to an open rectangle, excluding edge-only contact. -/
def SharedPatch (a : Cube R) (i : Fin 3) (b : Bool)
    (c : Cube R) (j : Fin 3) (d : Bool) : Prop :=
  ∃ l x h, Box l h x ∧ ∀ y, Box l h y →
    FaceInterior a i b (ground y) ∧ FaceInterior c j d (ground y)

def Matches (T : Cube R → Prop) (ink : Paint R) : Prop :=
  ∀ a, T a → ∀ c, T c → a ≠ c → ∀ i b j d,
    SharedPatch a i b c j d → ink a i b = ink c j d

/-- The reference panel, or a blank panel across one of its edges. -/
def Below (T : Cube R → Prop) (ink : Paint R) (U : Ray R → Prop) (color : Bool) : Prop :=
  ∃ a, T a ∧ (∀ x, a.inside x → x 2 < 0) ∧
    ∃ i b, ink a i b = color ∧ ∀ y, U y → FaceInterior a i b (ground y)

def Guard (T : Cube R → Prop) (ink : Paint R) (k : Fin 3) : Prop :=
  Below T ink (Neighbor k) false ∨ (∃ a, T a ∧ ∀ y, a.inside y ↔ Neighbor k y)

variable {T : Cube R → Prop} {ink : Paint R} {c : Cube R}

omit [OrderedRing R] in
private theorem inherit_color {U : Ray R → Prop} {b color : Bool} {i : Fin 3}
    (matchRule : Matches T ink) (below : Below T ink U color)
    (hc : T c) {x : Ray R} (hx : PositiveUnit x) (hi : c.inside x)
    (hit : Patch c i b U) : ink c i b = color := by
  obtain ⟨a,ha,low,j,d,tint,face⟩ := below
  have ne : a ≠ c := by
    rintro rfl
    exact lt_irrefl (lt_trans (hx 2).1 (low x hi))
  obtain ⟨l,u,h,mid,p⟩ := hit
  have patch : SharedPatch a j d c i b :=
    ⟨l,u,h,mid,fun y hy => ⟨face y (p y hy).1,(p y hy).2⟩⟩
  exact (matchRule _ ha _ hc ne j d i b patch).symm.trans tint

private theorem marked_exclusion (sep : DisjointCubes T) (rule : Matches T ink)
    (hc : T c) {x : Ray R} (hx : PositiveUnit x) (hi : c.inside x)
    {i : Fin 3} {b : Bool} (f : Bottom c i b) (mark : ink c i b = true)
    {j : Fin 3} (guard : Guard T ink j) :
    ∀ y, Neighbor j y → ¬ c.inside y := by
  intro y ny iy
  rcases guard with blank | ⟨a,ha,wall⟩
  · have localBox : Near (Neighbor j) y :=
      ⟨_,_,(neighbor_box j y).mp ny,fun _ => (neighbor_box j _).mpr⟩
    have e := inherit_color rule blank hc hx hi (bottom_patch f iy localBox)
    exact Bool.noConfusion (e.symm.trans mark)
  · have ne : a ≠ c := by
      rintro rfl
      exact lt_irrefl (lt_trans (hx j).1 ((wall x).mp hi).2.1)
    exact sep a ha c hc ne y ((wall y).mpr ny) iy

/-- A local alternative to the planar component argument of §16.
The opposing cube is exactly the positive cell. Its indicated marked
panel coincides with the entire closed square in the reference plane. -/
theorem marked_square (sep : DisjointCubes T)
    (cover : ∀ x, PositiveUnit x → ∃ c, T c ∧ c.contains x)
    (rule : Matches T ink)
    (base : ∃ a, T a ∧ ∀ x, a.inside x ↔ Neighbor 2 x)
    (red : Below T ink PositiveUnit true)
    (guards : ∀ j, j ≠ 2 → Guard T ink j) :
    ∃ c, T c ∧ AlignedAtOrigin c ∧ AtCell c origin ∧
      ∃ i b, Bottom c i b ∧ ink c i b = true ∧ WholeBottom c i b := by
  obtain ⟨c,hc,atZero,⟨x,hx,inside⟩,strip⟩ := plane_cover T sep cover
  obtain ⟨a,ha,eq⟩ := base
  have ne : a ≠ c := by
    rintro rfl
    exact lt_irrefl (lt_trans (hx 2).1 ((eq x).mp inside).2.1)
  have low : ∀ y, Neighbor 2 y → ¬ c.inside y :=
    fun y hy => sep a ha c hc ne y ((eq y).mpr hy)
  obtain ⟨i,h⟩ := plane_axis strip low ⟨x,hx,inside⟩
  have signed : ∃ b, Bottom c i b := by
    rcases h with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨b,face⟩ := signed
  have unit : Near PositiveUnit x := ⟨origin,fun _ => 1,hx,fun _ h => h⟩
  have mark := inherit_color rule red hc hx inside (bottom_patch face inside unit)
  have avoid (j : Fin 3) : ∀ y, Neighbor j y → ¬ c.inside y := by
    by_cases e : j = 2
    · exact e.symm ▸ low
    · exact marked_exclusion sep rule hc hx inside face mark (guards j e)
  obtain ⟨l,u,box,sub⟩ := inside_near inside
  have pos : InteriorPositive c.contains := by
    refine ⟨l,x,u,fun j => ⟨(hx j).1,box j⟩,?_⟩
    intro y hy j
    have k := sub y hy j
    exact ⟨le_of_lt k.1,le_of_lt k.2⟩
  have aligned := corner_alignment atZero pos avoid
  have cell := aligned_cell aligned
  exact ⟨c,hc,aligned,cell,i,b,face,mark,bottom_whole face cell⟩

end Chair.Spatial
