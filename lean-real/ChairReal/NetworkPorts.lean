import ChairReal.NetworkRealization
import ChairReal.NetworkConnected

/-!
# Physical sockets and their forced neighbors

Positions of nodes are doubled, while the lattice group acts on lower
corners of unit voxels. A tip records the deepest transfer at a panel.
-/
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Panels Chair.Census Chair.Rotations Set

def tips : List Transfer := transfers.filter fun a =>
  !(transfers.any fun b => b.v == a.v && b.n == a.n && b.delta == add a.delta (twice a.n))

def nodeAt (q : ℕ) (g : Γ) (v : Vec) :=
  add (sub (dbl g.1) (act g.2.val ones)) (scale (2*halfPitch q) (act g.2.val v))

def DisjointCopies (q : ℕ) [NeZero q] (S : Set Γ) : Prop :=
  ∀ g ∈ S, ∀ x ∈ chair q, ∀ h ∈ S, ∀ y ∈ chair q, point g x = point h y → g = h

def Forced (q : ℕ) (S : Set Γ) : Prop :=
  ∀ g ∈ S, ∀ a ∈ tips, ∃ h ∈ S, ∃ b ∈ tips,
    point h (atPort q (b.code true)) = point g (atPort q (a.code false)) ∧
    add (act g.2.val a.n) (act h.2.val b.n) = zero

def NodeSep (q : ℕ) (S : Set Γ) : Prop :=
  ∀ g ∈ S, ∀ v ∈ V, ∀ h ∈ S, ∀ w ∈ V,
    let z := sub (nodeAt q g v) (nodeAt q h w)
    z.x.natAbs ≤ 4 → z.y.natAbs ≤ 4 → z.z.natAbs ≤ 4 → g = h ∧ v = w

def Links (q : ℕ) (S : Set Γ) : Prop :=
  ∀ g ∈ S, ∀ a ∈ tips, ∃ h ∈ S, ∃ b ∈ tips,
    nodeAt q h b.v = add (nodeAt q g a.v) (scale (4*halfPitch q) (act g.2.val a.n)) ∧
    add (act g.2.val a.n) (act h.2.val b.n) = zero ∧
    add (act g.2.val a.delta) (act h.2.val b.delta) = zero

/-- Poses with physical origin in a fixed congruence class, allowing
all signed frames before the contacts have forced a common hand. -/
def AtGrid (q : ℕ) (S : Set Γ) (a : Vec) (p : Pose) : Prop :=
  ∃ g ∈ S, g.2.val = p.h ∧ sub (dbl g.1) (act g.2.val ones) =
    add (twice a) (scale (4*halfPitch q) p.d)

end Chair.Network
