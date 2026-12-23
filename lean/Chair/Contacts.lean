import Chair.Panels

/-!
# The two exceptions and the thirty ordinary contacts (§5 and Appendix B)

The ordinary list is an input extracted from the source distribution by
forming the sibling contacts and their child seams. Equality of this list
with the closure of all globally possible ordinary contacts remains open.
The full-rule vectors β oppose each other. Flicker's arrows agree.
-/

namespace Chair.Contacts
open Chair.Dissection Chair.Panels

inductive Color where | B | W | G deriving DecidableEq, Repr
open Color

def swap : Color → Color
  | B => W
  | W => B
  | G => G

def J : Vec := ⟨2,1,3⟩
def root : Pose := ⟨⟨1,2,3⟩,⟨0,0,0⟩⟩
def exceptional : List Pose :=
  [⟨⟨-1,3,2⟩,⟨-2,0,0⟩⟩, ⟨⟨3,-2,1⟩,⟨0,-2,0⟩⟩]

def ordinary : List Pose := [
  ⟨⟨-3,-1,2⟩,⟨0,0,2⟩⟩, ⟨⟨-3,-1,2⟩,⟨1,1,1⟩⟩, ⟨⟨-3,2,1⟩,⟨1,-1,-1⟩⟩,
  ⟨⟨-3,2,1⟩,⟨2,0,0⟩⟩, ⟨⟨-2,-3,1⟩,⟨0,0,2⟩⟩, ⟨⟨-2,-3,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨-2,1,3⟩,⟨-2,0,0⟩⟩, ⟨⟨-2,3,-1⟩,⟨0,-2,0⟩⟩, ⟨⟨-2,3,-1⟩,⟨1,-1,1⟩⟩,
  ⟨⟨-1,-2,3⟩,⟨0,0,-2⟩⟩, ⟨⟨-1,-2,3⟩,⟨0,0,2⟩⟩, ⟨⟨-1,-2,3⟩,⟨1,1,-1⟩⟩,
  ⟨⟨-1,-2,3⟩,⟨1,1,1⟩⟩, ⟨⟨-1,3,2⟩,⟨2,0,0⟩⟩, ⟨⟨1,-3,2⟩,⟨-1,1,-1⟩⟩,
  ⟨⟨1,-3,2⟩,⟨0,2,0⟩⟩, ⟨⟨1,2,3⟩,⟨-1,-1,-1⟩⟩, ⟨⟨1,2,3⟩,⟨1,1,1⟩⟩,
  ⟨⟨1,3,-2⟩,⟨0,0,2⟩⟩, ⟨⟨1,3,-2⟩,⟨1,1,1⟩⟩, ⟨⟨2,-1,3⟩,⟨0,-2,0⟩⟩,
  ⟨⟨2,1,-3⟩,⟨-1,-1,1⟩⟩, ⟨⟨2,1,-3⟩,⟨0,0,-2⟩⟩, ⟨⟨2,1,-3⟩,⟨0,0,2⟩⟩,
  ⟨⟨2,1,-3⟩,⟨1,1,1⟩⟩, ⟨⟨3,-2,1⟩,⟨0,2,0⟩⟩, ⟨⟨3,-1,-2⟩,⟨-2,0,0⟩⟩,
  ⟨⟨3,-1,-2⟩,⟨-1,1,1⟩⟩, ⟨⟨3,2,-1⟩,⟨0,0,2⟩⟩, ⟨⟨3,2,-1⟩,⟨1,1,1⟩⟩]

def colors : List Color := [
  B, W, G, W, B, G, B, G, W, G, W, B,
  W, G, W, B, W, G, B, B, B, W, G, G]

def arrows : List Vec := [
  ⟨0,1,0⟩, ⟨1,0,0⟩, ⟨1,1,0⟩, ⟨0,1,0⟩, ⟨1,0,0⟩, ⟨1,1,0⟩,
  ⟨0,0,1⟩, ⟨1,0,1⟩, ⟨1,0,0⟩, ⟨0,-1,-1⟩, ⟨0,1,0⟩, ⟨0,0,-1⟩,
  ⟨0,-1,0⟩, ⟨0,1,1⟩, ⟨0,0,1⟩, ⟨0,1,0⟩, ⟨0,0,-1⟩, ⟨-1,0,-1⟩,
  ⟨1,0,0⟩, ⟨-1,0,0⟩, ⟨0,-1,0⟩, ⟨-1,0,0⟩, ⟨-1,-1,0⟩, ⟨1,1,0⟩]

def betas : List Vec := [
  ⟨0,1,-1⟩, ⟨-1,0,1⟩, ⟨1,-1,0⟩, ⟨0,-1,-1⟩, ⟨1,0,1⟩, ⟨-1,1,0⟩,
  ⟨0,1,1⟩, ⟨1,0,-1⟩, ⟨-1,-1,0⟩, ⟨0,-1,1⟩, ⟨0,-1,1⟩, ⟨-1,0,-1⟩,
  ⟨1,1,0⟩, ⟨0,-1,1⟩, ⟨-1,0,-1⟩, ⟨1,1,0⟩, ⟨0,1,1⟩, ⟨1,0,-1⟩,
  ⟨1,0,-1⟩, ⟨-1,-1,0⟩, ⟨0,-1,-1⟩, ⟨1,0,1⟩, ⟨-1,1,0⟩, ⟨-1,1,0⟩]

def depths : List Nat := [
  1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 1, 1,
  1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 2]

def color (i : Nat) := colors[i-1]?.getD G
def arrow (i : Nat) := arrows[i-1]?.getD ⟨0,0,0⟩
def beta (i : Nat) := betas[i-1]?.getD ⟨0,0,0⟩
def depth (i : Nat) := depths[i-1]?.getD 0

theorem panel_data :
    colors.length = 24 ∧ arrows.length = 24 ∧ betas.length = 24 ∧ depths.length = 24 ∧
    (∀ i ∈ indices, (color i = G ↔ marked i = true) ∧
      depth i = (if marked i then 2 else 1)) ∧
    (∀ e ∈ panels.zipIdx 1, ∃ f ∈ panels.zipIdx 1,
      f.1 = (act J e.1.1, act J e.1.2) ∧ color f.2 = swap (color e.2) ∧
      arrow f.2 = act J (arrow e.2)) := by
  decide +kernel

def switched (b : Bool) (i : Nat) := if b then swap (color i) else color i

def lifts (p : Pose) (a b : Bool) : Bool :=
  (across root p).all fun (i,j) => switched a i == swap (switched b j)

def arrowMatch (p : Pose) : Bool :=
  (across root p).all fun (i,j) => arrow i == act p.h (arrow j)

def fullMatch (p : Pose) : Bool :=
  (across root p).all fun (i,j) =>
    depth i == depth j && add (beta i) (act p.h (beta j)) == (⟨0,0,0⟩ : Vec)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem ordinary_check : ordinary.length = 30 ∧ ordinary.Nodup ∧
    ∀ p ∈ ordinary, determinant p.h = 1 ∧ fullMatch p = true ∧ arrowMatch p = true ∧
      ∀ a b : Bool, lifts p a b = true ↔ a = b := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem exception_check : ∀ p ∈ exceptional, (across root p).length = 4 ∧
    fullMatch p = true ∧ ∀ a b : Bool, lifts p a b = false := by
  decide +kernel

end Chair.Contacts
