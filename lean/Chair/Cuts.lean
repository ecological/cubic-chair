import Std

/-!
# Uniqueness of the segment subdivision on a generic line (§16)

Represent each family of closed unit intervals by its set of left
endpoints. On a real line in ordinary coordinates, s x would be x + 1.
The proof needs only a strictly increasing shift moving each point
forward. Equality of the two unions on a dense set suffices.

If an endpoint falls strictly inside an interval on the other side,
there must be an interval immediately to its left. Repeating this
argument forces three consecutive intervals on either side. Thus the
protected-endpoint condition on just one side suffices. No enumeration
of components or local finiteness assumption on the cut is needed.

The second part uses this on both coordinate axes of a planar region.
Deriving alignment and the generic-cut hypotheses from the spatial
placement is separate.
-/

namespace Chair.Cuts
open Std

variable {α : Type} [LE α] [LT α] [IsLinearOrder α] [LawfulOrderLT α]

def DenseOnLine (U : α → Prop) : Prop :=
  ∀ a b, a < b → ∃ x, U x ∧ a < x ∧ x < b

def Covered (s : α → α) (A : α → Prop) (x : α) : Prop :=
  ∃ a, A a ∧ a ≤ x ∧ x ≤ s a

def DisjointInteriors (s : α → α) (A : α → Prop) : Prop :=
  ∀ a b, A a → A b → ∀ x, a < x → x < s a → b < x → x < s b → a = b

/-- No interval touches another on both ends. -/
def Protected (s : α → α) (A : α → Prop) : Prop :=
  ∀ a, A a → A (s a) → ¬ A (s (s a))

variable {U A B : α → Prop} {s : α → α} {a b : α}

private theorem reflect_lt (strict : ∀ x y, x < y → s x < s y)
    (h : s a < s b) : a < b := by
  rcases lt_trichotomy a b with e|e|e
  · exact e
  · subst b
    exact False.elim (lt_irrefl h)
  · exact False.elim (lt_irrefl (lt_trans h (strict _ _ e)))

private theorem separated (dense : DenseOnLine U)
    (strict : ∀ x y, x < y → s x < s y) (disj : DisjointInteriors s A)
    (ha : A a) (hb : A b) (e : a < b) : s a ≤ b := by
  apply not_lt.mp
  intro overlap
  obtain ⟨x,_,hx,hy⟩ := dense _ _ overlap
  have eq := disj a b ha hb x (lt_trans e hx) hy hx (lt_trans hy (strict _ _ e))
  subst b
  exact lt_irrefl e

/-- An endpoint inside the opposite interval has a predecessor.
The first test point finds an interval to the left. If it stops
short, a second point in the gap forces a disjoint interval whose
right endpoint would lie strictly past a. -/
private theorem predecessor (dense : DenseOnLine U)
    (strict : ∀ x y, x < y → s x < s y) (disj : DisjointInteriors s A)
    (same : ∀ x, U x → (Covered s A x ↔ Covered s B x))
    (ha : A a) (hb : B b) (lo : b < a) (hi : a < s b) :
    ∃ u, A u ∧ s u = a ∧ u < b := by
  have get (x) (hx : U x) (l : b < x) (r : x < a) : Covered s A x :=
    (same x hx).mpr ⟨b,hb,le_of_lt l,le_of_lt (lt_trans r hi)⟩
  obtain ⟨x,hx,hbx,hxa⟩ := dense _ _ lo
  obtain ⟨u,hu,hux,hxu⟩ := get x hx hbx hxa
  have end_le := separated dense strict disj hu ha (lt_of_le_of_lt hux hxa)
  refine ⟨u,hu,le_antisymm end_le ?_,reflect_lt strict (lt_of_le_of_lt end_le hi)⟩
  apply not_lt.mp
  intro gap
  obtain ⟨y,hy,huy,hya⟩ := dense _ _ gap
  have hbu := lt_of_lt_of_le hbx hxu
  obtain ⟨w,hw,hwy,hyw⟩ := get y hy (lt_trans hbu huy) hya
  have uw := reflect_lt strict (lt_of_lt_of_le huy hyw)
  have bw := lt_of_lt_of_le hbu (separated dense strict disj hu hw uw)
  have wa := separated dense strict disj hw ha (lt_of_le_of_lt hwy hya)
  exact not_le.mpr (lt_trans hi (strict _ _ bw)) wa

private theorem no_crossing (dense : DenseOnLine U)
    (strict : ∀ x y, x < y → s x < s y)
    (da : DisjointInteriors s A) (db : DisjointInteriors s B)
    (prot : Protected s A)
    (same : ∀ x, U x → (Covered s A x ↔ Covered s B x))
    (ha : A a) (hb : B b) (lo : b < a) (hi : a < s b) : False := by
  obtain ⟨u,hu,eu,ub⟩ := predecessor dense strict da same ha hb lo hi
  obtain ⟨v,hv,ev,vu⟩ := predecessor dense strict db (fun x h => (same x h).symm)
    hb hu ub (eu.symm ▸ lo)
  obtain ⟨w,hw,ew,_⟩ := predecessor dense strict da same hu hv vu (ev.symm ▸ ub)
  exact prot w hw (ew.symm ▸ hu) (by rw [ew,eu]; exact ha)

/-- Intervals of opposite families that overlap by positive length
have the same left endpoint. -/
theorem coincide (dense : DenseOnLine U)
    (strict : ∀ x y, x < y → s x < s y)
    (da : DisjointInteriors s A) (db : DisjointInteriors s B)
    (prot : Protected s A)
    (same : ∀ x, U x → (Covered s A x ↔ Covered s B x))
    (ha : A a) (hb : B b) (h : a < s b) (k : b < s a) : a = b := by
  rcases lt_trichotomy a b with e|e|e
  · obtain ⟨v,hv,ev,va⟩ := predecessor dense strict db (fun x h => (same x h).symm)
      hb ha e k
    exact False.elim (no_crossing dense strict da db prot same ha hv va (ev.symm ▸ e))
  · exact e
  · exact False.elim (no_crossing dense strict da db prot same ha hb e h)

/-- The two subdivisions agree on the entire line. In particular every
closed unit interval has an identical mate in the opposite family. -/
theorem same_intervals (dense : DenseOnLine U)
    (forward : ∀ x, x < s x) (strict : ∀ x y, x < y → s x < s y)
    (da : DisjointInteriors s A) (db : DisjointInteriors s B)
    (prot : Protected s A)
    (same : ∀ x, U x → (Covered s A x ↔ Covered s B x)) : A = B := by
  funext a
  apply propext
  obtain ⟨x,hx,hax,hxa⟩ := dense _ _ (forward a)
  constructor
  · intro ha
    obtain ⟨b,hb,hbx,hxb⟩ := (same x hx).mp ⟨a,ha,le_of_lt hax,le_of_lt hxa⟩
    have e := coincide dense strict da db prot same ha hb
      (lt_of_lt_of_le hax hxb) (lt_of_le_of_lt hbx hxa)
    exact e.symm ▸ hb
  · intro ha
    obtain ⟨b,hb,hbx,hxb⟩ := (same x hx).mpr ⟨a,ha,le_of_lt hax,le_of_lt hxa⟩
    have e := coincide dense strict da db prot same hb ha
      (lt_of_le_of_lt hbx hxa) (lt_of_lt_of_le hax hxb)
    exact e ▸ hb

/-! ## The two coordinates of an aligned square

The next statements assume that the square axes have already been
aligned. A square is specified by its lower left corner. The two
families need not be finite or have a common grid origin.
-/

/-- The open interiors of two squares cannot meet unless the squares agree. -/
def Apart (s : α → α) (F : α → α → Prop) : Prop :=
  ∀ a b c d, F a b → F c d → ∀ x y,
    a < x → x < s a → b < y → y < s b →
    c < x → x < s c → d < y → y < s d → a = c ∧ b = d

def Region (s : α → α) (F : α → α → Prop) (x y : α) : Prop :=
  ∃ a b, F a b ∧ a ≤ x ∧ x ≤ s a ∧ b ≤ y ∧ y ≤ s b

def flip (F : α → α → Prop) (a b : α) := F b a

def Slice (s : α → α) (F : α → α → Prop) (y a : α) : Prop :=
  ∃ b, F a b ∧ b < y ∧ y < s b

/-- A horizontal line at a generic height misses horizontal edges. -/
def GenericHeights (s : α → α) (F : α → α → Prop) (W : α → Prop) : Prop :=
  ∀ y, W y → ∀ a b, F a b → y ≠ b ∧ y ≠ s b

/-- For each square there is a vertical edge with no square abutting
its open segment from the other side. Use flip to express the same
condition for horizontal edges. -/
def ProtectedEdges (s : α → α) (F : α → α → Prop) : Prop :=
  ∀ a b, F a b →
    (∀ u v, F u v → s u = a → ∀ y, b < y → y < s b → v < y → y < s v → False) ∨
    (∀ u v, F u v → u = s a → ∀ y, b < y → y < s b → v < y → y < s v → False)

variable {F G : α → α → Prop} {W : α → Prop} {x y : α}

omit [LE α] [IsLinearOrder α] [LawfulOrderLT α] in
private theorem apart_flip (h : Apart s F) : Apart s (flip F) := by
  intro a b c d hab hcd x y ax xa by' yb cx xc dy yd
  have e := h b a d c hab hcd y x by' yb ax xa dy yd cx xc
  exact ⟨e.2,e.1⟩

omit [LT α] [IsLinearOrder α] [LawfulOrderLT α] in
private theorem region_flip : Region s (flip F) x y ↔ Region s F y x := by
  constructor <;> rintro ⟨a,b,h,ax,xa,by',yb⟩ <;> exact ⟨b,a,h,by',yb,ax,xa⟩

omit [LE α] [IsLinearOrder α] [LawfulOrderLT α] in
private theorem slice_apart (h : Apart s F) (y : α) : DisjointInteriors s (Slice s F y) := by
  rintro a c ⟨b,hb,by',yb⟩ ⟨d,hd,dy,yd⟩ x ax xa cx xc
  exact (h a b c d hb hd x y ax xa by' yb cx xc dy yd).1

omit [LE α] [IsLinearOrder α] [LawfulOrderLT α] in
theorem slice_protected (h : ProtectedEdges s F) (y : α) : Protected s (Slice s F y) := by
  rintro a ⟨b,hb,by',yb⟩ ⟨d,hd,dy,yd⟩ ⟨f,hf,fy,yf⟩
  rcases h _ _ hd with left | right
  · exact left _ _ hb rfl y dy yd by' yb
  · exact right _ _ hf rfl y dy yd fy yf

private theorem slice_covered (h : GenericHeights s F W) (hy : W y) :
    Covered s (Slice s F y) x ↔ Region s F x y := by
  constructor
  · rintro ⟨a,⟨b,hb,l,r⟩,lo,hi⟩
    exact ⟨a,b,hb,lo,hi,le_of_lt l,le_of_lt r⟩
  · rintro ⟨a,b,hb,lo,hi,l,r⟩
    obtain ⟨hl,hr⟩ := h y hy a b hb
    exact ⟨a,⟨b,hb,lt_of_le_of_ne l (Ne.symm hl),lt_of_le_of_ne r hr⟩,lo,hi⟩

private theorem slices (dense : DenseOnLine U)
    (forward : ∀ x, x < s x) (strict : ∀ x y, x < y → s x < s y)
    (df : Apart s F) (dg : Apart s G) (prot : ProtectedEdges s F)
    (gf : GenericHeights s F W) (gg : GenericHeights s G W)
    (same : ∀ x, U x → ∀ y, W y → (Region s F x y ↔ Region s G x y)) :
    ∀ y, W y → Slice s F y = Slice s G y := by
  intro y hy
  apply same_intervals dense forward strict (slice_apart df y) (slice_apart dg y)
    (slice_protected prot y)
  intro x hx
  rw [slice_covered gf hy, slice_covered gg hy]
  exact same x hx y hy

omit [LE α] [IsLinearOrder α] [LawfulOrderLT α] in
private theorem recover (dg : Apart s G)
    (hor : Slice s F y = Slice s G y) (ver : Slice s (flip F) x = Slice s (flip G) x)
    (ax : a < x) (xa : x < s a) (by' : b < y) (yb : y < s b) (h : F a b) : G a b := by
  have left : Slice s G y a := by rw [← hor]; exact ⟨b,h,by',yb⟩
  have low : Slice s (flip G) x b := by rw [← ver]; exact ⟨a,h,ax,xa⟩
  obtain ⟨d,hd,dy,yd⟩ := left
  obtain ⟨c,hc,cx,xc⟩ := low
  have e := dg a d c b hd hc x y ax xa dy yd cx xc by' yb
  exact e.2 ▸ hd

/-- Once the axes agree, equality of the marked regions at generic
points forces equality square by square. Protected edges on one side
suffice in both directions. -/
theorem same_squares (dx : DenseOnLine U) (dy : DenseOnLine W)
    (forward : ∀ x, x < s x) (strict : ∀ x y, x < y → s x < s y)
    (df : Apart s F) (dg : Apart s G)
    (px : ProtectedEdges s F) (py : ProtectedEdges s (flip F))
    (fx : GenericHeights s (flip F) U) (gx : GenericHeights s (flip G) U)
    (fy : GenericHeights s F W) (gy : GenericHeights s G W)
    (same : ∀ x, U x → ∀ y, W y → (Region s F x y ↔ Region s G x y)) :
    F = G := by
  funext a b
  apply propext
  obtain ⟨x,hx,ax,xa⟩ := dx _ _ (forward a)
  obtain ⟨y,hy,by',yb⟩ := dy _ _ (forward b)
  have hor := slices dx forward strict df dg px fy gy same y hy
  have ver := slices dy forward strict (apart_flip df) (apart_flip dg) py fx gx
    (fun v hv u hu => region_flip.trans ((same u hu v hv).trans region_flip.symm)) x hx
  exact ⟨recover dg hor ver ax xa by' yb, recover df hor.symm ver.symm ax xa by' yb⟩

end Chair.Cuts
