import ChairReal.ProjectionBounds

/-!
# The periodic network mask and its label field

The 216 entries are checked in both directions against the eleven
representatives in §7. The normal is a signed ternary vector. Mode 0
denotes O, mode −1 denotes F and modes 1, 2, 3 are the axes x, y, z.
-/

namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Offsets

def blocks : List Vec :=
  let l : List ℤ := [0,1,2,3,4,5]
  l.flatMap fun x => l.flatMap fun y => l.map fun z => ⟨x,y,z⟩

def weights : List Vec := axes ++ axes.map (sub zero)

def prototypes : List (Vec × ℤ × Vec) :=
  [(⟨0,0,0⟩, 0, ⟨-1,-1,-1⟩), (⟨0,0,1⟩, 1, ⟨0,0,1⟩),
   (⟨0,0,2⟩, 1, ⟨0,0,1⟩), (⟨0,1,1⟩, 3, ⟨0,1,1⟩),
   (⟨0,1,2⟩, 3, ⟨-1,-1,-1⟩), (⟨0,1,3⟩, 2, ⟨0,1,-1⟩),
   (⟨0,2,2⟩, -1, ⟨-1,-1,-1⟩), (⟨1,1,1⟩, 0, ⟨-1,-1,-1⟩),
   (⟨1,1,2⟩, 3, ⟨-1,-1,-1⟩), (⟨1,2,2⟩, 2, ⟨-1,-1,-1⟩),
   (⟨2,2,2⟩, 0, ⟨-1,-1,-1⟩)]

private def frames : List Vec :=
  [⟨-1,-2,3⟩, ⟨-1,2,-3⟩, ⟨1,-2,-3⟩, ⟨1,2,3⟩, ⟨-1,-3,-2⟩, ⟨-1,3,2⟩,
   ⟨1,-3,2⟩, ⟨1,3,-2⟩, ⟨-2,-1,-3⟩, ⟨-2,1,3⟩, ⟨2,-1,3⟩, ⟨2,1,-3⟩,
   ⟨-2,-3,1⟩, ⟨-2,3,-1⟩, ⟨2,-3,-1⟩, ⟨2,3,1⟩, ⟨-3,-1,2⟩, ⟨-3,1,-2⟩,
   ⟨3,-1,-2⟩, ⟨3,1,2⟩, ⟨-3,-2,-1⟩, ⟨-3,2,1⟩, ⟨3,-2,1⟩, ⟨3,2,-1⟩]

/-- Rotation about the center (5/2,5/2,5/2) of the block array. -/
def rotatedBlock (r b : Vec) : Vec :=
  let c := act r ⟨2*b.x-5,2*b.y-5,2*b.z-5⟩
  ⟨(5+c.x)/2,(5+c.y)/2,(5+c.z)/2⟩

def rotatedMode (r : Vec) (m : ℤ) : ℤ :=
  if m ≤ 0 then m else if r.x.natAbs = m.toNat then 1 else
    if r.y.natAbs = m.toNat then 2 else 3

private structure Entry where
  mode : ℤ
  weight : Vec
  source : ℕ
  frame : ℕ

-- The last two fields are indices into the representative and rotation lists.
-- They give a short coverage certificate and play no role in occupancy.
private def entries : List (List (List Entry)) := [
  [[⟨0,⟨-1,-1,-1⟩,0,19⟩, ⟨1,⟨0,0,1⟩,1,3⟩, ⟨1,⟨0,0,1⟩,2,3⟩, ⟨2,⟨0,0,-1⟩,2,11⟩, ⟨2,⟨0,0,-1⟩,1,11⟩, ⟨0,⟨-1,-1,1⟩,0,23⟩],
   [⟨3,⟨0,1,0⟩,1,15⟩, ⟨3,⟨0,1,1⟩,3,3⟩, ⟨3,⟨-1,-1,-1⟩,4,3⟩, ⟨2,⟨0,1,-1⟩,5,3⟩, ⟨2,⟨0,1,-1⟩,3,7⟩, ⟨1,⟨0,1,0⟩,1,7⟩],
   [⟨3,⟨0,1,0⟩,2,15⟩, ⟨3,⟨0,1,1⟩,5,6⟩, ⟨-1,⟨-1,-1,-1⟩,6,3⟩, ⟨-1,⟨-1,-1,1⟩,6,7⟩, ⟨2,⟨-1,-1,1⟩,4,7⟩, ⟨1,⟨0,1,0⟩,2,7⟩],
   [⟨1,⟨0,-1,0⟩,2,6⟩, ⟨2,⟨-1,1,-1⟩,4,6⟩, ⟨-1,⟨-1,1,-1⟩,6,6⟩, ⟨-1,⟨-1,1,1⟩,6,2⟩, ⟨3,⟨0,-1,-1⟩,5,7⟩, ⟨3,⟨0,-1,0⟩,2,14⟩],
   [⟨1,⟨0,-1,0⟩,1,6⟩, ⟨2,⟨0,-1,1⟩,3,6⟩, ⟨2,⟨0,-1,1⟩,5,2⟩, ⟨3,⟨-1,1,1⟩,4,2⟩, ⟨3,⟨0,-1,-1⟩,3,2⟩, ⟨3,⟨0,-1,0⟩,1,14⟩],
   [⟨0,⟨-1,1,-1⟩,0,22⟩, ⟨2,⟨0,0,1⟩,1,10⟩, ⟨2,⟨0,0,1⟩,2,10⟩, ⟨1,⟨0,0,-1⟩,2,2⟩, ⟨1,⟨0,0,-1⟩,1,2⟩, ⟨0,⟨-1,1,1⟩,0,18⟩]],
  [[⟨2,⟨1,0,0⟩,1,19⟩, ⟨1,⟨1,0,1⟩,3,19⟩, ⟨1,⟨1,0,1⟩,5,11⟩, ⟨3,⟨-1,-1,1⟩,4,11⟩, ⟨3,⟨1,0,-1⟩,3,11⟩, ⟨3,⟨1,0,0⟩,1,23⟩],
   [⟨2,⟨1,1,0⟩,3,15⟩, ⟨0,⟨-1,-1,-1⟩,7,19⟩, ⟨3,⟨-1,-1,-1⟩,8,3⟩, ⟨3,⟨-1,-1,1⟩,8,11⟩, ⟨0,⟨-1,-1,1⟩,7,23⟩, ⟨1,⟨1,1,0⟩,3,23⟩],
   [⟨2,⟨-1,-1,-1⟩,4,15⟩, ⟨2,⟨-1,-1,-1⟩,8,15⟩, ⟨2,⟨-1,-1,-1⟩,9,3⟩, ⟨3,⟨-1,-1,1⟩,9,7⟩, ⟨2,⟨-1,-1,1⟩,8,7⟩, ⟨1,⟨1,1,0⟩,5,14⟩],
   [⟨1,⟨1,-1,0⟩,5,15⟩, ⟨2,⟨-1,1,-1⟩,8,6⟩, ⟨3,⟨-1,1,-1⟩,9,6⟩, ⟨2,⟨-1,1,1⟩,9,2⟩, ⟨2,⟨-1,1,1⟩,8,14⟩, ⟨2,⟨-1,1,1⟩,4,14⟩],
   [⟨1,⟨1,-1,0⟩,3,22⟩, ⟨0,⟨-1,1,-1⟩,7,22⟩, ⟨3,⟨-1,1,-1⟩,8,10⟩, ⟨3,⟨-1,1,1⟩,8,2⟩, ⟨0,⟨-1,1,1⟩,7,18⟩, ⟨2,⟨1,-1,0⟩,3,14⟩],
   [⟨3,⟨1,0,0⟩,1,22⟩, ⟨3,⟨1,0,1⟩,3,10⟩, ⟨3,⟨-1,1,-1⟩,4,10⟩, ⟨1,⟨1,0,-1⟩,5,10⟩, ⟨1,⟨1,0,-1⟩,3,18⟩, ⟨2,⟨1,0,0⟩,1,18⟩]],
  [[⟨2,⟨1,0,0⟩,2,19⟩, ⟨1,⟨-1,-1,-1⟩,4,19⟩, ⟨-1,⟨-1,-1,-1⟩,6,19⟩, ⟨-1,⟨-1,-1,1⟩,6,11⟩, ⟨3,⟨1,0,-1⟩,5,17⟩, ⟨3,⟨1,0,0⟩,2,23⟩],
   [⟨2,⟨1,1,0⟩,5,21⟩, ⟨1,⟨-1,-1,-1⟩,8,19⟩, ⟨3,⟨-1,-1,-1⟩,9,19⟩, ⟨1,⟨-1,-1,1⟩,9,11⟩, ⟨1,⟨-1,-1,1⟩,8,23⟩, ⟨1,⟨-1,-1,1⟩,4,23⟩],
   [⟨-1,⟨-1,-1,-1⟩,6,15⟩, ⟨1,⟨-1,-1,-1⟩,9,15⟩, ⟨0,⟨-1,-1,-1⟩,10,19⟩, ⟨0,⟨-1,-1,1⟩,10,23⟩, ⟨2,⟨-1,-1,1⟩,9,23⟩, ⟨-1,⟨-1,-1,1⟩,6,23⟩],
   [⟨-1,⟨-1,1,-1⟩,6,22⟩, ⟨2,⟨-1,1,-1⟩,9,22⟩, ⟨0,⟨-1,1,-1⟩,10,22⟩, ⟨0,⟨-1,1,1⟩,10,18⟩, ⟨1,⟨-1,1,1⟩,9,14⟩, ⟨-1,⟨-1,1,1⟩,6,14⟩],
   [⟨1,⟨-1,1,-1⟩,4,22⟩, ⟨1,⟨-1,1,-1⟩,8,22⟩, ⟨1,⟨-1,1,-1⟩,9,10⟩, ⟨3,⟨-1,1,1⟩,9,18⟩, ⟨1,⟨-1,1,1⟩,8,18⟩, ⟨2,⟨1,-1,0⟩,5,20⟩],
   [⟨3,⟨1,0,0⟩,2,22⟩, ⟨3,⟨1,0,1⟩,5,16⟩, ⟨-1,⟨-1,1,-1⟩,6,10⟩, ⟨-1,⟨-1,1,1⟩,6,18⟩, ⟨1,⟨-1,1,1⟩,4,18⟩, ⟨2,⟨1,0,0⟩,2,18⟩]],
  [[⟨3,⟨-1,0,0⟩,2,21⟩, ⟨3,⟨-1,0,1⟩,5,19⟩, ⟨-1,⟨1,-1,-1⟩,6,9⟩, ⟨-1,⟨1,-1,1⟩,6,17⟩, ⟨1,⟨1,-1,1⟩,4,17⟩, ⟨2,⟨-1,0,0⟩,2,17⟩],
   [⟨1,⟨1,-1,-1⟩,4,21⟩, ⟨1,⟨1,-1,-1⟩,8,21⟩, ⟨1,⟨1,-1,-1⟩,9,9⟩, ⟨3,⟨1,-1,1⟩,9,17⟩, ⟨1,⟨1,-1,1⟩,8,17⟩, ⟨2,⟨-1,1,0⟩,5,23⟩],
   [⟨-1,⟨1,-1,-1⟩,6,21⟩, ⟨2,⟨1,-1,-1⟩,9,21⟩, ⟨0,⟨1,-1,-1⟩,10,21⟩, ⟨0,⟨1,-1,1⟩,10,17⟩, ⟨1,⟨1,-1,1⟩,9,13⟩, ⟨-1,⟨1,-1,1⟩,6,13⟩],
   [⟨-1,⟨1,1,-1⟩,6,12⟩, ⟨1,⟨1,1,-1⟩,9,12⟩, ⟨0,⟨1,1,-1⟩,10,16⟩, ⟨0,⟨1,1,1⟩,10,20⟩, ⟨2,⟨1,1,1⟩,9,20⟩, ⟨-1,⟨1,1,1⟩,6,20⟩],
   [⟨2,⟨-1,-1,0⟩,5,22⟩, ⟨1,⟨1,1,-1⟩,8,16⟩, ⟨3,⟨1,1,-1⟩,9,16⟩, ⟨1,⟨1,1,1⟩,9,8⟩, ⟨1,⟨1,1,1⟩,8,20⟩, ⟨1,⟨1,1,1⟩,4,20⟩],
   [⟨2,⟨-1,0,0⟩,2,16⟩, ⟨1,⟨1,1,-1⟩,4,16⟩, ⟨-1,⟨1,1,-1⟩,6,16⟩, ⟨-1,⟨1,1,1⟩,6,8⟩, ⟨3,⟨-1,0,-1⟩,5,18⟩, ⟨3,⟨-1,0,0⟩,2,20⟩]],
  [[⟨3,⟨-1,0,0⟩,1,21⟩, ⟨3,⟨-1,0,1⟩,3,9⟩, ⟨3,⟨1,-1,-1⟩,4,9⟩, ⟨1,⟨-1,0,-1⟩,5,9⟩, ⟨1,⟨-1,0,-1⟩,3,17⟩, ⟨2,⟨-1,0,0⟩,1,17⟩],
   [⟨1,⟨-1,1,0⟩,3,21⟩, ⟨0,⟨1,-1,-1⟩,7,21⟩, ⟨3,⟨1,-1,-1⟩,8,9⟩, ⟨3,⟨1,-1,1⟩,8,1⟩, ⟨0,⟨1,-1,1⟩,7,17⟩, ⟨2,⟨-1,1,0⟩,3,13⟩],
   [⟨1,⟨-1,1,0⟩,5,12⟩, ⟨2,⟨1,-1,-1⟩,8,5⟩, ⟨3,⟨1,-1,-1⟩,9,5⟩, ⟨2,⟨1,-1,1⟩,9,1⟩, ⟨2,⟨1,-1,1⟩,8,13⟩, ⟨2,⟨1,-1,1⟩,4,13⟩],
   [⟨2,⟨1,1,-1⟩,4,12⟩, ⟨2,⟨1,1,-1⟩,8,12⟩, ⟨2,⟨1,1,-1⟩,9,0⟩, ⟨3,⟨1,1,1⟩,9,4⟩, ⟨2,⟨1,1,1⟩,8,4⟩, ⟨1,⟨-1,-1,0⟩,5,13⟩],
   [⟨2,⟨-1,-1,0⟩,3,12⟩, ⟨0,⟨1,1,-1⟩,7,16⟩, ⟨3,⟨1,1,-1⟩,8,0⟩, ⟨3,⟨1,1,1⟩,8,8⟩, ⟨0,⟨1,1,1⟩,7,20⟩, ⟨1,⟨-1,-1,0⟩,3,20⟩],
   [⟨2,⟨-1,0,0⟩,1,16⟩, ⟨1,⟨-1,0,1⟩,3,16⟩, ⟨1,⟨-1,0,1⟩,5,8⟩, ⟨3,⟨1,1,1⟩,4,8⟩, ⟨3,⟨-1,0,-1⟩,3,8⟩, ⟨3,⟨-1,0,0⟩,1,20⟩]],
  [[⟨0,⟨1,-1,-1⟩,0,21⟩, ⟨2,⟨0,0,1⟩,1,9⟩, ⟨2,⟨0,0,1⟩,2,9⟩, ⟨1,⟨0,0,-1⟩,2,1⟩, ⟨1,⟨0,0,-1⟩,1,1⟩, ⟨0,⟨1,-1,1⟩,0,17⟩],
   [⟨1,⟨0,1,0⟩,1,5⟩, ⟨2,⟨0,1,1⟩,3,5⟩, ⟨2,⟨0,1,1⟩,5,1⟩, ⟨3,⟨1,-1,1⟩,4,1⟩, ⟨3,⟨0,1,-1⟩,3,1⟩, ⟨3,⟨0,1,0⟩,1,13⟩],
   [⟨1,⟨0,1,0⟩,2,5⟩, ⟨2,⟨1,-1,-1⟩,4,5⟩, ⟨-1,⟨1,-1,-1⟩,6,5⟩, ⟨-1,⟨1,-1,1⟩,6,1⟩, ⟨3,⟨0,1,-1⟩,5,4⟩, ⟨3,⟨0,1,0⟩,2,13⟩],
   [⟨3,⟨0,-1,0⟩,2,12⟩, ⟨3,⟨0,-1,1⟩,5,5⟩, ⟨-1,⟨1,1,-1⟩,6,0⟩, ⟨-1,⟨1,1,1⟩,6,4⟩, ⟨2,⟨1,1,1⟩,4,4⟩, ⟨1,⟨0,-1,0⟩,2,4⟩],
   [⟨3,⟨0,-1,0⟩,1,12⟩, ⟨3,⟨0,-1,1⟩,3,0⟩, ⟨3,⟨1,1,-1⟩,4,0⟩, ⟨2,⟨0,-1,-1⟩,5,0⟩, ⟨2,⟨0,-1,-1⟩,3,4⟩, ⟨1,⟨0,-1,0⟩,1,4⟩],
   [⟨0,⟨1,1,-1⟩,0,16⟩, ⟨1,⟨0,0,1⟩,1,0⟩, ⟨1,⟨0,0,1⟩,2,0⟩, ⟨2,⟨0,0,-1⟩,2,8⟩, ⟨2,⟨0,0,-1⟩,1,8⟩, ⟨0,⟨1,1,1⟩,0,20⟩]]]

private def entry (b : Vec) : Entry :=
  ((entries.getD b.x.toNat []).getD b.y.toNat []).getD b.z.toNat ⟨0,zero,11,24⟩

def mode (b : Vec) : ℤ := (entry b).mode
def weight (b : Vec) : Vec := (entry b).weight

set_option maxHeartbeats 3000000 in
private theorem frame_table : frames.Perm rotations := by decide +kernel

set_option maxHeartbeats 5000000 in
/-- All prescribed rotations give the recorded mode and weight, including
every competing description of a block with nontrivial stabilizer. -/
theorem orbit_table : ∀ p ∈ prototypes, ∀ r ∈ rotations,
    let b := rotatedBlock r p.1
    mode b = rotatedMode r p.2.1 ∧ weight b = act r p.2.2 := by
  intro p hp r hr
  have chk : ∀ a ∈ prototypes, ∀ g ∈ frames,
      let b := rotatedBlock g a.1
      mode b = rotatedMode g a.2.1 ∧ weight b = act g a.2.2 := by decide +kernel
  exact chk p hp r (frame_table.mem_iff.mpr hr)

set_option maxHeartbeats 5000000 in
/-- All 216 entries arise from the prescription in §7. -/
theorem orbit_coverage : ∀ b ∈ blocks, ∃ p ∈ prototypes, ∃ r ∈ rotations,
    rotatedBlock r p.1 = b := by
  have chk : ∀ b ∈ blocks,
      (entry b).source < prototypes.length ∧ (entry b).frame < frames.length ∧
      rotatedBlock (frames.getD (entry b).frame zero)
        (prototypes.getD (entry b).source (zero,0,zero)).1 = b := by decide +kernel
  intro b hb
  obtain ⟨hp,hr,eq⟩ := chk b hb
  refine ⟨_, ?_, _, frame_table.mem_iff.mp ?_, eq⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact List.getElem_mem _
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact List.getElem_mem _

set_option maxHeartbeats 5000000 in
theorem block_counts : blocks.length = 216 ∧ blocks.Nodup ∧
    (blocks.filter fun b => mode b > 0).length = 168 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem weight_range : (∀ b ∈ blocks, weight b ∈ weights) ∧
    (∀ w ∈ weights, ∃ b ∈ blocks, weight b = w) := by decide +kernel

def Aligned (w v : Vec) : Prop := w = v ∨ w = sub zero v
instance (w v : Vec) : Decidable (Aligned w v) := by unfold Aligned; infer_instance

def moved (rev : Bool) (s b : Vec) : Vec :=
  let a := if rev then sub ⟨5,5,5⟩ b else b
  ⟨(a.x+s.x)%6,(a.y+s.y)%6,(a.z+s.z)%6⟩

set_option maxHeartbeats 5000000 in
/-- The labels of just two blocks detect all 431 nonidentity candidates
for a shift, possibly composed with inversion, on the 6 × 6 × 6 array. -/
theorem two_probes : ∀ rev : Bool, ∀ s ∈ blocks,
    Aligned (weight ⟨0,1,1⟩) (weight (moved rev s ⟨0,1,1⟩)) →
    Aligned (weight ⟨1,0,2⟩) (weight (moved rev s ⟨1,0,2⟩)) →
    rev = false ∧ s = zero := by decide +kernel

def scale (n : ℤ) (v : Vec) : Vec := ⟨n*v.x,n*v.y,n*v.z⟩

private def dual (w v : Vec) : Vec :=
  let xy : Vec := ⟨v.y,-v.x,0⟩
  let xz : Vec := ⟨v.z,0,-v.x⟩
  let yz : Vec := ⟨0,v.z,-v.y⟩
  let a := if dot w xy ≠ 0 then xy else if dot w xz ≠ 0 then xz else yz
  scale (2 / dot w a) a

set_option maxHeartbeats 5000000 in
private theorem minor_check : ∀ w ∈ weights, ∀ v ∈ weights, ¬ Aligned w v →
    dot w (dual w v) = 2 ∧ dot v (dual w v) = 0 := by decide +kernel

private theorem dot_add (w a b : Vec) : dot w (add a b) = dot w a + dot w b := by
  simp only [dot,add]
  ring

private theorem dot_scale (w a : Vec) (t : ℤ) : dot w (scale t a) = t * dot w a := by
  simp only [dot,scale]
  ring

private theorem aligned_symm {w v : Vec} (h : Aligned w v) : Aligned v w := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp [sub,zero])

/-- Two different labels permit arbitrary simultaneous targets for every odd q,
including composite q. -/
theorem simultaneous {q : ℤ} (odd : ∃ k : ℤ, q = 2*k+1) {w v : Vec}
    (hw : w ∈ weights) (hv : v ∈ weights) (ne : ¬ Aligned w v) (a b : ℤ) :
    ∃ z, q ∣ dot w z - a ∧ q ∣ dot v z - b := by
  obtain ⟨k,rfl⟩ := odd
  obtain ⟨ww,vw⟩ := minor_check w hw v hv ne
  obtain ⟨vv,wv⟩ := minor_check v hv w hw (fun h => ne (aligned_symm h))
  refine ⟨scale (k+1) (add (scale a (dual w v)) (scale b (dual v w))), ⟨a,?_⟩,⟨b,?_⟩⟩
  · rw [dot_scale, dot_add, dot_scale, dot_scale, ww, wv]
    ring
  · rw [dot_scale, dot_add, dot_scale, dot_scale, vw, vv]
    ring

/-- A unit index inside a block of side q. -/
def Inside (q : ℕ) (u : Vec) : Prop :=
  (0 ≤ u.x ∧ u.x < q) ∧ (0 ≤ u.y ∧ u.y < q) ∧ 0 ≤ u.z ∧ u.z < q

def target (q : ℕ) (b u : Vec) : ℤ :=
  if mode b = 0 then 0 else if mode b = -1 then ((q : ℤ) - 1) / 2 else
  if 3 ≤ coord (mode b) b then coord (mode b) u else (q : ℤ) - 1 - coord (mode b) u

/-- Membership in the periodic mask in coordinates (k,b,u) of §7. -/
def Occupied (q : ℕ) (k b u : Vec) : Prop :=
  (q : ℤ) ∣ dot (weight b) k - target q b u

def MaskPartition {q : ℕ} (d : Fin q → Vec) : Prop :=
  ∀ k, ∀ b ∈ blocks, ∀ u, Inside q u → ∃! i, Occupied q (sub k (d i)) b u

private theorem shifted {q : ℕ} (k x b u : Vec) :
    Occupied q (sub k x) b u ↔ (dot (weight b) x : ZMod q) =
      ((dot (weight b) k - target q b u : ℤ) : ZMod q) := by
  rw [Occupied, ZMod.intCast_eq_intCast_iff_dvd_sub, show
    dot (weight b) (sub k x) - target q b u =
      dot (weight b) k - target q b u - dot (weight b) x by
        simp only [dot,sub]; ring]

private theorem projected {q : ℕ} {d : Fin q → Vec} (h : Projects d)
    {w : Vec} (hw : w ∈ weights) :
    Function.Injective (fun i => (dot w (d i) : ZMod q)) := by
  rcases List.mem_append.mp hw with h₁ | h₂
  · exact h w h₁
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h₂
    intro i j eq
    have neg (x : Vec) : dot (sub zero v) x = -dot v x := by simp only [dot,sub,zero]; ring
    simp only [neg,Int.cast_neg,neg_inj] at eq
    exact h v hv eq

private theorem right_unit : ∀ w ∈ axes, ∃ v ∈ axes, dot w v = 1 := by decide +kernel

/-- On a common large-cell grid the thirteen tests are exactly equivalent
to unique ownership of every ambient unit cell by the translated masks. -/
theorem mask_partition_iff {q : ℕ} (hq : 0 < q) (d : Fin q → Vec) :
    MaskPartition d ↔ Projects d := by
  letI : NeZero q := ⟨hq.ne'⟩
  constructor
  · intro partition w hw i j he
    obtain ⟨b,hb,rfl⟩ := weight_range.2 w (List.mem_append.mpr (.inl hw))
    obtain ⟨v,_,hv⟩ := right_unit _ hw
    let k := add (d i) (scale (target q b zero) v)
    have eq : dot (weight b) k - target q b zero = dot (weight b) (d i) := by
      unfold k
      rw [dot_add, dot_scale, hv]
      ring
    have uniq := partition k b hb zero (by simp [Inside,zero,hq])
    apply uniq.unique
    · rw [shifted,eq]
    · rw [shifted,eq]
      exact he.symm
  · intro h k b hb u _
    let f := fun i => (dot (weight b) (d i) : ZMod q)
    have bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨projected h (weight_range.1 b hb), by rw [Fintype.card_fin,ZMod.card]⟩
    obtain ⟨i,hi⟩ := bij.2 ((dot (weight b) k - target q b u : ℤ) : ZMod q)
    exact ⟨i,(shifted ..).mpr hi, fun j hj => bij.1 (((shifted ..).mp hj).trans hi.symm)⟩

theorem direction_partition {q : ℕ} (hq : 0 < q) (cop : q.Coprime 210) :
    MaskPartition (progression q direction) :=
  (mask_partition_iff hq _).mpr (direction_projects cop)

end Chair.Network
