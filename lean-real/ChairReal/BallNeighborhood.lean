import ChairReal.BallCavity
import ChairReal.BallRecognition

/-!
# Discrete local recognition suffices

A rooted neighborhood uses the box center of its root as origin. Its
translations are in small-cube units, and either hand is allowed. The
packing need only supply the seven demanded sites of every member.
Every Euclidean tiling supplies such a packing in every root chart.
-/

noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Chair.Spatial Chair.Census
open Chair.Dissection Chair.Rotations Chair.Contacts Chair.BallPacking Set

/-- These conditions use only the signed integer poses and finite cell lists.
There is no assumption of coverage of other sites, even displacements,
or properness of the frames. -/
structure Neighborhood (T : Pose → Prop) : Prop where
  origin : T root
  signed : ∀ p, T p → p.h ∈ allFrames
  apart : ∀ p, T p → ∀ q, T q → ∀ a ∈ paper, ∀ b ∈ paper,
    cell p (small a) = cell q (small b) → p = q
  fill : ∀ p, T p → ∀ d ∈ demands, ∃ q, T q ∧ q ≠ p ∧
    ∃ a ∈ paper, cell q (small a) = cell p (small d)

/-- The remaining assertion of the finite neighborhood analysis in §15. -/
def NeighborhoodRule : Prop :=
  ∀ T, Neighborhood T → ∀ x ∈ ring, ∃ r ∈ ordinary ++ exceptional,
    x ∈ cells r ∧ T (scale r)

/-- From box-centered poses to poses acting directly on the lower corners
of the paper's list. -/
def atBox (p : Pose) : Pose := composePose p ⟨identity,⟨-2,-2,-2⟩⟩

private theorem atBox_site (p : Pose) (a : Cell) :
    cell (atBox p) (index a) = cell p (small a) := by
  rw [atBox,compose_cell]
  apply congrArg (cell p)
  change add (twice ⟨-2,-2,-2⟩) (index a) = _
  simp only [small,twice,index,add,Vec.mk.injEq]
  omega

private theorem atBox_frame {p : Pose} (hp : p.h ∈ allFrames) : (atBox p).h = p.h :=
  (show ∀ r ∈ allFrames, act r identity = r by decide +kernel) _ hp

private theorem atBox_inj {p q : Pose} (hp : p.h ∈ allFrames) (hq : q.h ∈ allFrames)
    (eq : atBox p = atBox q) : p = q := by
  have e : p.h = q.h := (atBox_frame hp).symm.trans
    ((congrArg Pose.h eq).trans (atBox_frame hq))
  have d := congrArg Pose.d eq
  simp only [atBox,composePose,e,add,Vec.mk.injEq,Int.add_left_inj] at d
  exact (Pose.mk.injEq ..).mpr ⟨e,(Vec.mk.injEq ..).mpr d⟩

private theorem atBox_onto {g : Pose} (hg : g.h ∈ allFrames) :
    ∃ q, q.h ∈ allFrames ∧ atBox q = g := by
  let q : Pose := ⟨g.h,sub g.d (act g.h ⟨-2,-2,-2⟩)⟩
  refine ⟨q,hg,(Pose.mk.injEq ..).mpr ⟨atBox_frame (p := q) hg,?_⟩⟩
  simp [q,sub,add]

def chartPacking (F : Family) (c : E3 ≃ᵢ E3) (p : Pose) : Prop :=
  p.h ∈ allFrames ∧ onGrid (rebase F c) (atBox p)

theorem chart_neighborhood {F : Family} (h : tiles paper F) {c f : E3 ≃ᵢ E3}
    (hf : inCoords f = gridMotion (editPose root)) (m : f.trans c ∈ F) :
    Neighborhood (chartPacking F c) := by
  have t := rebase_tiles h c
  constructor
  · have e : (f.trans c).trans c.symm = f := by
      ext x
      simp
    exact ⟨by decide +kernel,by decide +kernel,f,⟨_,m,e⟩,hf⟩
  · exact fun _ hp => hp.1
  · intro p hp q hq a ha b hb eq
    rw [← atBox_site,← atBox_site] at eq
    exact atBox_inj hp.1 hq.1 (grid_separation t hp.2 hq.2 ha hb eq).1
  · intro p hp d hd
    obtain ⟨g,hg,ne,a,ha,e⟩ := grid_demands t hp.2 hd
    obtain ⟨q,hq,rfl⟩ := atBox_onto hg.1
    rw [atBox_site,atBox_site] at e
    exact ⟨q,⟨hq,hg⟩,fun ep => ne (congrArg atBox ep),a,ha,e⟩

theorem local_owners_of_neighborhood {F : Family} (h : tiles paper F)
    (rule : NeighborhoodRule) : LocalOwners F := by
  intro c f hf m x hx
  obtain ⟨r,hr,mem,_,_,g,⟨u,hu,rfl⟩,eq⟩ := rule _ (chart_neighborhood h hf m) x hx
  refine ⟨r,hr,mem,_,eq,?_⟩
  have e : (u.trans c.symm).trans c = u := by
    ext v
    simp
  rwa [e]

end Chair.BallTopology
