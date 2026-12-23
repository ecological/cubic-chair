import Std

/-!
# The eight children of the cubic chair

Coordinates are integers. A cell is represented by **twice** its center.
The dissection theorem concerns the seven occupied cells in each of eight
child poses. Its conclusion includes multiplicity, so it checks for both
holes and overlaps. It makes no assumption about colors or matching laws
and does not establish recognizability in an arbitrary tiling.

The comparison table at the end is adapted from Ioannis Tsiokos,
*A Strongly Aperiodic Monotile in Three Dimensions*, Table 1,
https://arxiv.org/abs/2609.19214 and the associated Chair44 data
https://github.com/ioannist/six-birds-tiles/blob/main/lean/R44/R44/Generated/CoreData.lean
(© 2026 Ioannis Tsiokos, CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
The proof here uses only Lean's standard library.
-/

namespace Chair.Dissection

structure Vec where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def add (a b : Vec) : Vec := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def sub (a b : Vec) : Vec := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def twice (a : Vec) : Vec := add a a
def ones : Vec := ⟨1,1,1⟩

/-- One signed index in a row triple. The proper-frame test excludes
all values outside ±1, ±2, ±3. -/
def coord (i : Int) (v : Vec) : Int :=
  if i = 1 then v.x else if i = -1 then -v.x else
  if i = 2 then v.y else if i = -2 then -v.y else
  if i = 3 then v.z else if i = -3 then -v.z else 0

def act (h v : Vec) : Vec := ⟨coord h.x v, coord h.y v, coord h.z v⟩

structure Pose where
  h : Vec
  d : Vec
  deriving DecidableEq, Repr

def corners : List Vec :=
  let signs : List Int := [-1,1]
  signs.flatMap fun x => signs.flatMap fun y => signs.map fun z => ⟨x,y,z⟩

/-- The chair omits the positive corner. -/
def V : List Vec := corners.erase ones

/-- The manuscript's substitution table, ordered by displacement with
the central child last. Each row stores the signed frame first. -/
def K : List Pose := [
  ⟨⟨ 1, 2, 3⟩, ⟨-1,-1,-1⟩⟩,
  ⟨⟨ 2, 1,-3⟩, ⟨-1,-1, 1⟩⟩,
  ⟨⟨ 1,-3, 2⟩, ⟨-1, 1,-1⟩⟩,
  ⟨⟨ 3,-1,-2⟩, ⟨-1, 1, 1⟩⟩,
  ⟨⟨-3, 2, 1⟩, ⟨ 1,-1,-1⟩⟩,
  ⟨⟨-2, 3,-1⟩, ⟨ 1,-1, 1⟩⟩,
  ⟨⟨-1,-2, 3⟩, ⟨ 1, 1,-1⟩⟩,
  ⟨⟨ 1, 2, 3⟩, ⟨ 0, 0, 0⟩⟩]

def cell (p : Pose) (v : Vec) : Vec := add (twice p.d) (act p.h v)

def childCells : List Vec := K.flatMap fun p => V.map (cell p)

/-- Splitting each enlarged unit cube into eight unit cubes gives the
independent target list 2V + {−1,1}³. -/
def doubledChair : List Vec :=
  V.flatMap fun v => corners.map fun w => add (twice v) w

/-- Determinant from the images of the three coordinate vectors. -/
def determinant (h : Vec) : Int :=
  let a := act h ⟨1,0,0⟩
  let b := act h ⟨0,1,0⟩
  let c := act h ⟨0,0,1⟩
  a.x * (b.y * c.z - b.z * c.y) - b.x * (a.y * c.z - a.z * c.y)
    + c.x * (a.y * b.z - a.z * b.y)

/-- Each frame is a signed permutation of determinant +1. -/
theorem proper_frames : ∀ p ∈ K,
    [p.h.x.natAbs, p.h.y.natAbs, p.h.z.natAbs].Perm [1,2,3] ∧
    determinant p.h = 1 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Eight seven-cell children cover exactly the 56 distinct unit cells of
the doubled chair, each once. Permutation equality counts multiplicities. -/
theorem children_partition :
    K.length = 8 ∧ V.length = 7 ∧ childCells.length = 56 ∧
    childCells.Nodup ∧ childCells.Perm doubledChair := by
  decide +kernel

/-- An arbitrary doubled center belongs to the doubled chair exactly when
it is the image of an occupied cell of one of the eight children. -/
theorem covered_iff (x : Vec) :
    x ∈ doubledChair ↔ ∃ p ∈ K, ∃ v ∈ V, cell p v = x := by
  rw [← children_partition.2.2.2.2.mem_iff]
  simp only [childCells, List.mem_flatMap, List.mem_map]

/-- The R44 table uses zero-based permutations, separate signs, and a shift
relative to the corner of the bounding box. -/
structure CornerPose where
  perm : Vec
  signs : Vec
  u : Vec

def r44 : List CornerPose := [
  ⟨⟨0,1,2⟩, ⟨ 1, 1, 1⟩, ⟨0,0,0⟩⟩,
  ⟨⟨1,0,2⟩, ⟨ 1, 1,-1⟩, ⟨0,0,4⟩⟩,
  ⟨⟨0,2,1⟩, ⟨ 1,-1, 1⟩, ⟨0,4,0⟩⟩,
  ⟨⟨2,0,1⟩, ⟨ 1,-1,-1⟩, ⟨0,4,4⟩⟩,
  ⟨⟨2,1,0⟩, ⟨-1, 1, 1⟩, ⟨4,0,0⟩⟩,
  ⟨⟨1,2,0⟩, ⟨-1, 1,-1⟩, ⟨4,0,4⟩⟩,
  ⟨⟨0,1,2⟩, ⟨-1,-1, 1⟩, ⟨4,4,0⟩⟩,
  ⟨⟨0,1,2⟩, ⟨ 1, 1, 1⟩, ⟨1,1,1⟩⟩]

/-- The reference child has center 1 and the parent has center 2·1
in the corner convention. Thus d = u + H·1 − 2·1. -/
def recenter (p : CornerPose) : Pose :=
  let h : Vec := ⟨p.signs.x * (p.perm.x + 1),
                  p.signs.y * (p.perm.y + 1),
                  p.signs.z * (p.perm.z + 1)⟩
  ⟨h, sub (add p.u (act h ones)) (twice ones)⟩

/-- The eight recentered rows agree in order. This compares the two
transcribed pose lists, without importing any theorem about R44. -/
theorem r44_recenter : r44.map recenter = K := by
  decide +kernel

end Chair.Dissection
