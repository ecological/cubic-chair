import Chair.BinaryOwners

/-!
# Successive guarantees of grid occupancy (§17)

In doubled coordinates a triple consists of a proposed absent center and
its two axial neighbors. A cover of D by registered poses must avoid the
whole proposed triple, including all transported copies of D.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels

def initial : List Vec := Chair.Transmission.ring marked

def middle : List Vec := ring.filter fun x =>
  !([⟨-3,-1,-1⟩,⟨-3,-1,1⟩,⟨-1,-3,-1⟩,⟨-1,-3,1⟩] : List Vec).contains x

def triple (x n : Vec) : List Vec := [x,add x (twice n),sub x (twice n)]

def Impossible (D H : List Vec) : Prop :=
  ∀ A : Pose → Prop, (∀ x ∈ D, ∃ p, A p ∧ x ∈ cells p) →
    (∀ p, A p → p ∈ binaryPool) →
    (∀ p, A p → ∀ q, A q → p ≠ q → compatible binaryBetween p q = true) →
    (∀ p, A p → ∀ y ∈ V ++ D, cell p y ∉ H) → False

def Pass (D E : List Vec) : Prop :=
  ∀ x ∈ E, ∀ n ∈ normals, (∀ y ∈ V ++ D, y ∉ triple x n) →
    Impossible D (triple x n)

theorem gap_sizes : initial.length = 8 ∧ middle.length = 18 ∧ ring.length = 22 := by
  decide +kernel

end Chair.Census
