import Chair.BallSteps

/-!
# Four intrinsic corners of the edited solid

The list below records integral vertices. The kernel checks that it includes
the corners of every constituent cube. In this list an ordered tetrahedron
with six specified squared distances can be placed only one way.
-/

namespace Chair.BallTopology.Landmarks
open Chair.BallSteps

def A : Cell := ⟨-1,3,4⟩
def B : Cell := ⟨5,0,1⟩
def C : Cell := ⟨2,0,-1⟩
def O : Cell := ⟨0,0,0⟩

def vertices : List Cell := [
  ⟨-1,2,3⟩, ⟨-1,2,4⟩, ⟨-1,3,3⟩, ⟨-1,3,4⟩, ⟨0,0,0⟩, ⟨0,0,1⟩,
  ⟨0,0,2⟩, ⟨0,0,3⟩, ⟨0,0,4⟩, ⟨0,1,0⟩, ⟨0,1,1⟩, ⟨0,1,2⟩,
  ⟨0,1,3⟩, ⟨0,1,4⟩, ⟨0,1,5⟩, ⟨0,2,0⟩, ⟨0,2,1⟩, ⟨0,2,2⟩,
  ⟨0,2,3⟩, ⟨0,2,4⟩, ⟨0,2,5⟩, ⟨0,3,0⟩, ⟨0,3,1⟩, ⟨0,3,2⟩,
  ⟨0,3,3⟩, ⟨0,3,4⟩, ⟨0,4,0⟩, ⟨0,4,1⟩, ⟨0,4,3⟩, ⟨0,4,4⟩,
  ⟨1,0,-1⟩, ⟨1,0,0⟩, ⟨1,0,1⟩, ⟨1,0,2⟩, ⟨1,0,3⟩, ⟨1,0,4⟩,
  ⟨1,1,-1⟩, ⟨1,1,0⟩, ⟨1,1,1⟩, ⟨1,1,2⟩, ⟨1,1,3⟩, ⟨1,1,4⟩,
  ⟨1,1,5⟩, ⟨1,2,0⟩, ⟨1,2,1⟩, ⟨1,2,2⟩, ⟨1,2,3⟩, ⟨1,2,4⟩,
  ⟨1,2,5⟩, ⟨1,3,0⟩, ⟨1,3,1⟩, ⟨1,3,2⟩, ⟨1,3,3⟩, ⟨1,3,4⟩,
  ⟨1,4,0⟩, ⟨1,4,1⟩, ⟨1,4,2⟩, ⟨1,4,3⟩, ⟨1,4,4⟩, ⟨1,5,0⟩,
  ⟨1,5,1⟩, ⟨2,0,-1⟩, ⟨2,0,0⟩, ⟨2,0,1⟩, ⟨2,0,2⟩, ⟨2,0,3⟩,
  ⟨2,1,-1⟩, ⟨2,1,0⟩, ⟨2,1,1⟩, ⟨2,1,2⟩, ⟨2,1,3⟩, ⟨2,1,4⟩,
  ⟨2,2,0⟩, ⟨2,2,1⟩, ⟨2,2,2⟩, ⟨2,2,3⟩, ⟨2,2,4⟩, ⟨2,3,-1⟩,
  ⟨2,3,0⟩, ⟨2,3,1⟩, ⟨2,3,2⟩, ⟨2,3,3⟩, ⟨2,3,4⟩, ⟨2,4,-1⟩,
  ⟨2,4,0⟩, ⟨2,4,1⟩, ⟨2,4,2⟩, ⟨2,4,3⟩, ⟨2,4,4⟩, ⟨2,5,0⟩,
  ⟨2,5,1⟩, ⟨3,-1,2⟩, ⟨3,-1,3⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨3,0,2⟩,
  ⟨3,0,3⟩, ⟨3,0,4⟩, ⟨3,1,0⟩, ⟨3,1,1⟩, ⟨3,1,2⟩, ⟨3,1,3⟩,
  ⟨3,1,4⟩, ⟨3,2,0⟩, ⟨3,2,1⟩, ⟨3,2,2⟩, ⟨3,2,3⟩, ⟨3,2,4⟩,
  ⟨3,3,-1⟩, ⟨3,3,0⟩, ⟨3,3,1⟩, ⟨3,3,2⟩, ⟨3,3,3⟩, ⟨3,4,-1⟩,
  ⟨3,4,0⟩, ⟨3,4,1⟩, ⟨3,4,2⟩, ⟨3,4,3⟩, ⟨4,-1,2⟩, ⟨4,-1,3⟩,
  ⟨4,0,0⟩, ⟨4,0,1⟩, ⟨4,0,2⟩, ⟨4,0,3⟩, ⟨4,0,4⟩, ⟨4,1,0⟩,
  ⟨4,1,1⟩, ⟨4,1,2⟩, ⟨4,1,3⟩, ⟨4,1,4⟩, ⟨4,2,1⟩, ⟨4,2,2⟩,
  ⟨4,2,3⟩, ⟨4,2,4⟩, ⟨4,3,0⟩, ⟨4,3,1⟩, ⟨4,3,2⟩, ⟨4,4,0⟩,
  ⟨4,4,1⟩, ⟨4,4,2⟩, ⟨5,0,1⟩, ⟨5,0,2⟩, ⟨5,1,1⟩, ⟨5,1,2⟩]

def corners (a p : Cell) : Prop :=
  (p.x = a.x ∨ p.x = a.x + 1) ∧ (p.y = a.y ∨ p.y = a.y + 1) ∧
  (p.z = a.z ∨ p.z = a.z + 1)

def bracket (a b x : Int) : Prop := a+b ≤ 2*x ∧ 2*x ≤ a+b+2
def permits (a b p : Cell) : Prop :=
  bracket a.x b.x p.x ∧ bracket a.y b.y p.y ∧ bracket a.z b.z p.z

def exposed (p : Cell) : Prop := (∃ a ∈ paper, corners a p) ∧
  ∀ a ∈ paper, ∀ b ∈ paper, permits a b p → a = b ∧ corners a p

def d2 (a b : Cell) : Int :=
  (a.x-b.x)*(a.x-b.x)+(a.y-b.y)*(a.y-b.y)+(a.z-b.z)*(a.z-b.z)

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem four_exposed : exposed A ∧ exposed B ∧ exposed C ∧ exposed O := by
  unfold exposed permits bracket corners
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem all_vertices : ∀ a ∈ paper, ∀ i ∈ [a.x,a.x+1], ∀ j ∈ [a.y,a.y+1],
    ∀ k ∈ [a.z,a.z+1], Cell.mk i j k ∈ vertices := by decide +kernel

private def pairs : List (Cell × Cell) :=
  let p : List (Cell × Cell) := [(A,B),(⟨0,1,5⟩,⟨3,4,-1⟩),(⟨1,5,0⟩,⟨4,-1,3⟩)]
  p ++ p.map Prod.swap

private theorem stage1 :
    ∀ a ∈ vertices, ∀ b ∈ vertices, d2 a b = 54 → (a,b) ∈ pairs := by decide +kernel

private theorem stage2 :
    ∀ p ∈ pairs, ∀ c ∈ vertices, d2 p.1 c = 43 → d2 p.2 c = 13 →
      p.1 = A ∧ p.2 = B ∧ c = C := by decide +kernel

private theorem stage3 :
    ∀ d ∈ vertices, d2 A d = 26 → d2 B d = 26 → d2 C d = 5 → d = O := by decide +kernel

theorem rigid :
    ∀ a ∈ vertices, ∀ b ∈ vertices, d2 a b = 54 →
    ∀ c ∈ vertices, d2 a c = 43 → d2 b c = 13 →
    ∀ d ∈ vertices, d2 a d = 26 → d2 b d = 26 → d2 c d = 5 →
    a = A ∧ b = B ∧ c = C ∧ d = O := by
  intro a ha b hb hab c hc hac hbc d hd had hbd hcd
  have h : a = A ∧ b = B ∧ c = C := stage2 _ (stage1 _ ha _ hb hab) c hc hac hbc
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl,rfl,stage3 _ hd had hbd hcd⟩

end Chair.BallTopology.Landmarks
