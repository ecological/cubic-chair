import ChairReal.GroupBridge

/-! # Unsigned axes of an isometric placement -/
noncomputable section
namespace Chair.Network
open Chair.Spatial.RealSpace

def axis (i : Fin 3) : E3 := euclid (fun j => if j = i then 1 else 0)

def HasAxis (e : E3 ≃ᵢ E3) (v : E3) : Prop :=
  ∃ i : Fin 3, (∀ x : E3, ∀ t : ℝ, e (x + t • axis i) = e x + t • v) ∨
    (∀ x : E3, ∀ t : ℝ, e (x + t • axis i) = e x - t • v)

end Chair.Network
