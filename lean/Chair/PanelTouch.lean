import Chair.ExposedRule
import Chair.PanelCoord

/-!
# A shared patch of registered panels is a discrete contact

At a point in the relative interior of a grid panel, exactly one of its
three coordinates is an integer. The other two determine their open unit
intervals uniquely. Hence a single such point common to two distinct
cells determines the opposite normals and the step between their sites.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels
open Chair.Contacts Chair.Rotations

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Lean.Grind.Ring.intCast

private theorem normal_image : ∀ r ∈ allFrames, ∀ n ∈ normals, act r n ∈ normals := by
  decide +kernel

private theorem direction : ∀ n ∈ normals, ∀ k t : Fin 3, ∀ b f : Bool,
    component n t = (if f then -component (down k b) k else component (down k b) k) →
    n = down t (if f then !b else b) := by
  decide +kernel

private def OnPanel (x : Vec) (k : Fin 3) (b : Bool) (y : Ray R) : Prop :=
  y k = (if b then lower R x k + 1 else lower R x k) ∧
    ∀ i, i ≠ k → lower R x i < y i ∧ y i < lower R x i + 1

private theorem on_panel {a : Cube R} {p : Pose} {v : Vec} {k : Fin 3} {b : Bool} {i : Nat}
    {y : Ray R} (hp : RepresentsPose a p) (he : ((v,down k b),i) ∈ panels.zipIdx 1)
    (h : FaceInterior (part a v) k b y) :
    Site (cell p v) ∧ ∃ t g, act p.h (down k b) = down t g ∧ OnPanel (cell p v) t g y := by
  have spec : ∀ e ∈ panels.zipIdx 1, e.1.1 ∈ V ∧ e.1.2 ∈ normals := by decide +kernel
  have hv : v ∈ V := (spec _ he).1
  have hn : down k b ∈ normals := (spec _ he).2
  have site : Site (cell p v) := site_of_mem (proper_frame hp.1)
    ((proper_cells p).mem_iff.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))
  obtain ⟨r,hr,_,coord⟩ := register_frame site hv (hp.2 v hv)
  have eq := represents_unique hr hp
  subst r
  obtain ⟨t,f,rot,axisCoord⟩ := coord k
  let g := if f then !b else b
  have endpt : y t = (if g then lower R (cell p v) t + 1 else lower R (cell p v) t) := by
    have e := h.1
    rw [axisCoord] at e
    unfold g
    cases b <;> cases f <;> grind
  refine ⟨site,t,g,direction _ (normal_image _ hp.1 _ hn) k t b f (rot _ hn),endpt,?_⟩
  obtain ⟨σ,_,sur,flip,form⟩ := part_alignment (hp.2 v hv)
  have openSide (m) (hm : m ≠ k) : lower R (cell p v) (σ m) < y (σ m) ∧
      y (σ m) < lower R (cell p v) (σ m) + 1 := by
    have e := h.2 m hm
    rw [form] at e
    split at e <;> grind
  have axisEq : σ k = t := by
    obtain ⟨m,em⟩ := sur t
    by_cases e : m = k
    · exact e ▸ em
    have side := openSide m e
    rw [em] at side
    grind
  intro z hz
  obtain ⟨m,rfl⟩ := sur z
  exact openSide m (fun e => hz ((congrArg σ e).trans axisEq))

private theorem overlap {x y : Vec} {i : Fin 3} {z : R}
    (hx : lower R x i < z ∧ z < lower R x i + 1)
    (hy : lower R y i ≤ z ∧ z ≤ lower R y i + 1) : lower R x i = lower R y i := by
  have step (a b : Int) (e : (a : R) < (b : R) + 1) : a ≤ b := by
    have h : a < b + 1 := OrderedRing.lt_of_intCast_lt_intCast (R := R) _ _
      (by rw [Ring.intCast_add,Ring.intCast_one]; exact e)
    omega
  unfold lower at hx hy ⊢
  have e := le_antisymm (step _ _ (lt_of_lt_of_le hx.1 hy.2))
    (step _ _ (lt_of_le_of_lt hy.1 hx.2))
  rw [e]

private theorem adjacent {x y : Vec} {z : Ray R} {k j : Fin 3} {b d : Bool}
    (hx : Site x) (hy : Site y) (ne : x ≠ y)
    (a : OnPanel x k b z) (c : OnPanel y j d z) :
    add (down k b) (down j d) = zero ∧ y = add x (twice (down k b)) := by
  have e := a.1
  have f := c.1
  have axisEq : k = j := by
    apply Classical.byContradiction
    intro diff
    have one : (0:R) < 1 := OrderedRing.zero_lt_one
    have h : lower R x k ≤ z k ∧ z k ≤ lower R x k + 1 := by grind
    have side := c.2 k diff
    have same := overlap side h
    grind
  subst j
  have side (i) (hi : i ≠ k) : lower R x i = lower R y i :=
    overlap (a.2 i hi) ⟨le_of_lt (c.2 i hi).1,le_of_lt (c.2 i hi).2⟩
  have diff : d ≠ b := by
    intro eq
    subst d
    apply ne
    apply lower_injective (R := R) hx hy
    funext i
    by_cases hi : i = k
    · subst i
      grind
    exact side i hi
  have rev : d = !b := by cases b <;> cases d <;> grind
  subst d
  constructor
  · exact (show ∀ i s, add (down i s) (down i (!s)) = zero by decide +kernel) k b
  cases b
  · have step : add x (twice (down k false)) = sub x (twice (axial k)) := by
      simp only [down,Bool.false_eq_true,if_false,twice,zero,sub,add,Vec.mk.injEq]
      omega
    rw [step]
    apply lower_injective (R := R) hy (site_minus x hx k)
    funext i
    rw [lower_minus]
    split
    · subst i
      grind
    · exact (side i (by assumption)).symm
  · apply lower_injective (R := R) hy (site_plus x hx k)
    funext i
    rw [lower_plus]
    split
    · subst i
      grind
    · exact (side i (by assumption)).symm

theorem point_across {a a' : Cube R} {p q : Pose} {v w : Vec} {k j : Fin 3}
    {b d : Bool} {i l : Nat} (hp : RepresentsPose a p) (hq : RepresentsPose a' q)
    (he : ((v,down k b),i) ∈ panels.zipIdx 1) (hf : ((w,down j d),l) ∈ panels.zipIdx 1)
    (disj : cell p v ≠ cell q w)
    {y : Ray R} (ha : FaceInterior (part a v) k b y) (hb : FaceInterior (part a' w) j d y) :
    (i,l) ∈ across p q := by
  obtain ⟨hx,t,g,ep,ap⟩ := on_panel hp he ha
  obtain ⟨hy,u,r,eq,aq⟩ := on_panel hq hf hb
  refine (mem_across_iff _ _ _ _).mpr ⟨v,_,w,_,he,hf,?_⟩
  rw [ep,eq]
  exact adjacent hx hy disj ap aq

theorem touch_across {a a' s : Cube R} {p q : Pose} {v w : Vec} {k j : Fin 3}
    {b d : Bool} {i l : Nat} (hp : RepresentsPose a p) (hq : RepresentsPose a' q)
    (he : ((v,down k b),i) ∈ panels.zipIdx 1) (hf : ((w,down j d),l) ∈ panels.zipIdx 1)
    (disj : cell p v ≠ cell q w)
    (meet : SharedPatch (toSeed s (part a v)) k b (toSeed s (part a' w)) j d) :
    (i,l) ∈ across p q := by
  obtain ⟨_,_,_,mid,f⟩ := meet
  have h := f _ mid
  simp only [FaceInterior,toSeed_coord] at h
  exact point_across hp hq he hf disj h.1 h.2

end Chair.Spatial
