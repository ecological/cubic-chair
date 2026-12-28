import Chair.Contacts
import Chair.Covers
import Chair.Transmission
import Chair.Rotations

/-! Shared definitions for the finite shell census of Lemma 1. -/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def allFrames : List Vec := rows.filter fun r => determinant r == 1 || determinant r == -1
def shifts : List Int := [-2,-1,0,1,2]

def placements (fs : List Vec) : List Pose :=
  fs.flatMap fun h => shifts.flatMap fun x => shifts.flatMap fun y =>
    shifts.map fun z => ⟨h, ⟨x,y,z⟩⟩

def cells (p : Pose) : List Vec := V.map (cell p)
def rootCells : List Vec := cells root
def ring : List Vec := Chair.Transmission.ring fun _ => true
def disjoint (p q : Pose) : Bool := (cells p).all fun x => !(cells q).contains x
def touchesRoot (p : Pose) : Bool := disjoint root p && (cells p).any fun x => ring.contains x

def binaryBetween (p q : Pose) : Bool :=
  (across p q).all fun (i,j) => marked i == marked j

def fullBetween (p q : Pose) : Bool :=
  (across p q).all fun (i,j) =>
    depth i == depth j &&
      add (act p.h (beta i)) (act q.h (beta j)) == (⟨0,0,0⟩ : Vec)

def touchingFor (h : Vec) : List Pose := (placements [h]).filter touchesRoot
def block (fs : List Vec) (start count : Nat) : List Vec := (fs.drop start).take count

def fullTouching : List Pose := allFrames.flatMap touchingFor
def binaryTouching : List Pose := rotations.flatMap touchingFor

def fullFor (h : Vec) : List Pose := (touchingFor h).filter fun p => fullBetween root p
def binaryFor (h : Vec) : List Pose := (touchingFor h).filter fun p => binaryBetween root p
def fullPool : List Pose := allFrames.flatMap fullFor
def binaryPool : List Pose := rotations.flatMap binaryFor

def compatible (rule : Pose → Pose → Bool) (p q : Pose) : Bool :=
  disjoint p q && rule p q && rule q p

def owners (_openCells : List Vec) (available : List Pose) (x : Vec) : Nat :=
  (available.filter fun p => (cells p).contains x).length

private def better (openCells : List Vec) (available : List Pose) (a b : Vec) : Vec :=
  if owners openCells available b < owners openCells available a then b else a

def pivot (openCells : List Vec) (available : List Pose) : Option Vec :=
  match openCells with
  | [] => none
  | x :: xs => some (xs.foldl (better openCells available) x)

def remaining (openCells : List Vec) (p : Pose) : List Vec :=
  openCells.filter fun x => !(cells p).contains x

def allowed (rule : Pose → Pose → Bool) (available : List Pose) (p : Pose) : List Pose :=
  available.filter fun q => compatible rule p q

def search : Nat → (Pose → Pose → Bool) → List Vec → List Pose → List (List Pose)
  | 0, _, openCells, _ => if openCells.isEmpty then [[]] else []
  | fuel+1, rule, openCells, available =>
      match pivot openCells available with
      | none => [[]]
      | some x =>
          (available.filter fun p => (cells p).contains x).flatMap fun p =>
            (search fuel rule (remaining openCells p) (allowed rule available p)).map (p :: ·)

def fullShells := search ring.length fullBetween ring fullPool
def binaryShells := search ring.length binaryBetween ring binaryPool
def used (shells : List (List Pose)) : List Pose := shells.flatten.eraseDups

def touchCounts (fs : List Vec) : List Nat := fs.map fun h => (touchingFor h).length
def fullCounts (fs : List Vec) : List Nat := fs.map fun h => (fullFor h).length
def binaryCounts (fs : List Vec) : List Nat := fs.map fun h => (binaryFor h).length

end Chair.Census
