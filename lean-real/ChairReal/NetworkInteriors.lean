import ChairReal.NetworkLines

/-! # Choosing common interior witnesses

A finite succession of small translations puts any given finite set
of points in interiors of their respective covering cubes. At each
stage the allowed translations form a nonempty open set.
-/
noncomputable section
namespace Chair.Network
open Chair.Spatial.RealSpace Set

def allows (x : E3) (A : Set E3) : Set E3 := {z | z + x ∈ interior A}

theorem allows_open (x : E3) (A : Set E3) : IsOpen (allows x A) :=
  isOpen_interior.preimage (continuous_id.add continuous_const)

theorem choose_cube (x : E3) {U : Set E3} (op : IsOpen U) (ne : U.Nonempty)
    {P : (E3 ≃ᵢ E3) → Prop} (h : ∀ z ∈ U, ∃ g, P g ∧ z + x ∈ block g) :
    ∃ g, P g ∧ (U ∩ allows x (block g)).Nonempty := by
  obtain ⟨z,hz⟩ := ne
  obtain ⟨g,hg,k⟩ := h z hz
  let e := IsometryEquiv.addRight x
  have m : IsOpen (e '' U) := e.toHomeomorph.isOpenMap _ op
  obtain ⟨_,⟨w,hw,rfl⟩,inside⟩ :=
    mem_closure_iff.mp (block_dense k) (e '' U) m ⟨z,hz,rfl⟩
  exact ⟨g,hg,w,hw,inside⟩

end Chair.Network
