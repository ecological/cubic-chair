import Chair.BallSteps
import Chair.Frame

/-! # Executable finite test for the 56-cube solid

The soundness proof is in ChairReal.BallSearch. This module contains
the computational definitions shared by that proof and the program.
-/
namespace Chair.BallPacking
open Chair.BallSteps Chair.Dissection

def small (a : Cell) : Vec := ⟨2*a.x-3,2*a.y-3,2*a.z-3⟩

end Chair.BallPacking

namespace Chair.BallTopology
open Chair.BallSteps Chair.Census Chair.Dissection Chair.Rotations Chair.Contacts Chair.BallPacking

def scale (g : Pose) : Pose := ⟨g.h, twice g.d⟩

/-- The seven distinct demands, in the original lower-corner coordinates. -/
def demands : List Cell :=
  [⟨0,1,0⟩, ⟨0,3,1⟩, ⟨0,3,2⟩, ⟨1,0,3⟩, ⟨2,0,3⟩, ⟨2,2,2⟩, ⟨3,1,0⟩]

namespace Search

def owns (p : Pose) (x : Vec) : Bool :=
  paper.any fun a => cell p (small a) == x

def hits (p q : Pose) : Bool := demands.any fun d => owns q (cell p (small d))

def sites := paper.map small

def localHit (x : Vec) : Bool :=
  x.x.natAbs ≤ 5 && x.y.natAbs ≤ 5 && x.z.natAbs ≤ 5 && sites.contains x

def clear (p q : Pose) : Bool :=
  let r := composePose (inversePose q) p
  r.d.x.natAbs > 5 || r.d.y.natAbs > 5 || r.d.z.natAbs > 5 ||
    sites.all fun x => !localHit (cell r x)

def directed (live : List Pose) (p q : Pose) : Bool :=
  let r := composePose (inversePose q) p
  !(demands.any fun d => localHit (cell r (small d))) ||
    live.contains (composePose (inversePose p) q)

def coexist (live : List Pose) (p q : Pose) : Bool :=
  p == q || (clear p q && directed live p q && directed live q p)

/-- For one demand, one orientation and one cell, there is at most
one possible translation. -/
def place (r x y : Vec) : Pose :=
  let u := sub x (act r y)
  ⟨r,⟨u.x/2,u.y/2,u.z/2⟩⟩

def initial : List Pose :=
  ((demands.flatMap fun d => allFrames.flatMap fun r =>
    paper.map fun a => place r (small d) (small a)).filter (clear root)).eraseDups

def options (live patch : List Pose) (p : Pose) (d : Cell) : List Pose :=
  ((live.filter fun r => sites.contains (cell (inversePose r) (small d))).map (composePose p)).filter
    fun q => patch.all (coexist live q)

def extend (live : List Pose) : List (Pose × Cell) → List Pose → List (List Pose)
  | [], s => [s]
  | (p,d) :: ds, s =>
    if s.any (fun q => owns q (cell p (small d))) then extend live ds s
    else (options live s p d).flatMap fun q => extend live ds (q :: s)

def complete (live s : List Pose) : List (List Pose) :=
  extend live (s.flatMap fun p => demands.map (p, ·)) s

/-- For testing existence alone there is no need to materialize every
completion. Assign one owner to each seed demand. The same owner can
serve several demands. Process the shortest option lists first. -/
def shortest (ls : List (List Pose)) :=
  ls.mergeSort fun a b => a.length ≤ b.length

def possible (live : List Pose) : Nat → List (List Pose) → Bool
  | 0, _ | _, [] => true
  | n+1, l :: ls => l.any fun q =>
    possible live n (shortest (ls.map fun u => u.filter (coexist live q)))

/-- Every actual owner must have a compatible partner in each of
the other domains, including those already reduced to one owner. -/
def support (live : List Pose) (ls : List (List Pose)) :=
  shortest (ls.map fun l => l.filter fun q => ls.all fun u => u.any (coexist live q))

def canComplete (live s : List Pose) : Bool :=
  let ls := s.flatMap fun p => demands.map (options live s p)
  let sorted := shortest ls
  let pruned := if live.length > 100 then support live (support live sorted) else sorted
  possible live ls.length pruned

def narrow (live : List Pose) : List Pose :=
  live.filter fun p => canComplete live [root,p]

def stars (live : List Pose) : List (List Pose) :=
  (complete live [root]).filter (canComplete live)

def continuations (table : List (List Pose)) (live patch : List Pose) (p : Pose) : List (List Pose) :=
  (table.map fun s => s.map (composePose p)).filter fun s =>
    s.all fun q => patch.all (coexist live q)

def common (ss : List (List Pose)) : List Pose :=
  (ss.headD []).filter fun q => ss.all (fun s => s.contains q)

def grow (table : List (List Pose)) (live patch : List Pose) : List Pose :=
  (patch ++ patch.flatMap fun p => common (continuations table live patch p)).eraseDups

def ringTest (patch : List Pose) : Bool :=
  ring.all fun x => (ordinary ++ exceptional).any fun r =>
    (cells r).contains x && patch.contains (scale r)

def test (live : List Pose) : Bool :=
  let table := stars live
  table.all fun s => ringTest (grow table live (grow table live s))

end Search
end Chair.BallTopology
