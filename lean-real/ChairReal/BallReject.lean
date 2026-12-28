import ChairReal.BallLive

/-! # Certificates that a pair of tiles cannot occur

A row asks for an owner of one demand on one tile in the patch.
Each candidate is either retained or supplied with a collision
witness or a previously forbidden relative pose. Only two levels
of rows are needed. Bad indices fall back to the root, a known
demand or an actual cube. A missing witness keeps the candidate.
-/

namespace Chair.BallTopology.Search
open Chair.BallSteps Chair.Dissection Chair.Census Chair.Contacts Chair.BallPacking

def Dead (D : List Pose) : Prop :=
  ∀ g ∈ D, ∀ T, Neighborhood T → ¬ T g

def Offers (L : Cell → List Pose) : Prop :=
  ∀ T, Neighborhood T → ∀ d ∈ demands, ∃ p ∈ L d, T p ∧ owns p (small d)

def atTile (s : List Pose) (i : Nat) := s[i]?.getD root
def atDemand (i : Nat) := demands[i]?.getD ⟨0,1,0⟩
def atCube (i : Nat) := paper[i]?.getD ⟨0,0,0⟩

/-- A code below 3136 specifies two incident cubes. A larger code
specifies the index of a forbidden pose and the order of the pair. -/
def clash (D : List Pose) (p q : Pose) (k : Nat) : Bool :=
  if k < 3136 then
    p != q && cell p (small (atCube (k/56))) == cell q (small (atCube (k%56)))
  else
    match D[(k-3136)/2]? with
    | none => false
    | some g => if k%2 = 0 then composePose p g == q else composePose q g == p

structure Row where
  which : Nat
  codes : List Nat

def remain (D s : List Pose) : List Pose → List Nat → List Pose
  | [], _ => []
  | qs, [] => qs
  | q :: qs, k :: ks =>
    if k != 0 && clash D (atTile s ((k-1)%4)) q ((k-1)/4) then remain D s qs ks
    else q :: remain D s qs ks

def ask (D : List Pose) (L : Cell → List Pose) (s : List Pose) (r : Row) : List Pose :=
  let p := atTile s (r.which / 7)
  let d := atDemand (r.which % 7)
  remain D s ((L d).map (composePose p)) r.codes

def closeRows (D : List Pose) (L : Cell → List Pose) (s : List Pose) :
    List Pose → List Row → Bool
  | [], [] => true
  | p :: ps, r :: rs => (ask D L (p::s) r).isEmpty && closeRows D L s ps rs
  | _, _ => false

def rejects (D : List Pose) (L : Cell → List Pose) (g : Pose) (cert : Row × List Row) : Bool :=
  let s := [root,g]
  closeRows D L s (ask D L s cert.1) cert.2

end Chair.BallTopology.Search
