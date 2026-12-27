import Chair.GridPoints
import Chair.CensusCore

/-!
# Encoding an aligned spatial frame by a discrete pose (§16)

The spatial convention gives the output axis and sign of each input axis.
The grid stores one signed input index per output row. The finite check
below converts between those conventions on the seven chair cells and
their panel normals. The parity of the doubled cell centers then determines the integer displacement
that places any specified cell at a given site.
-/

namespace Chair.Spatial
open Chair.Dissection Chair.Census Chair.Panels

private def triple {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

private theorem triple_eta {α : Type} (u : Fin 3 → α) :
    triple (u 0) (u 1) (u 2) = u := by
  funext i
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem frame_table :
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ p q s : Bool, ∃ r ∈ allFrames,
      ∀ i, ∀ v ∈ V ++ normals, component (act r v) (triple a b c i) =
        if triple p q s i then -component v i else component v i := by
  decide +kernel

theorem encode_frame (σ : Fin 3 → Fin 3) (inj : Function.Injective σ) (f : Fin 3 → Bool) :
    ∃ r ∈ allFrames, ∀ i, ∀ v ∈ V ++ normals, component (act r v) (σ i) =
      if f i then -component v i else component v i := by
  have h := frame_table (σ 0) (σ 1) (σ 2) (fun e => (by decide : (0 : Fin 3) ≠ 1) (inj e))
    (fun e => (by decide : (0 : Fin 3) ≠ 2) (inj e))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (inj e)) (f 0) (f 1) (f 2)
  rwa [triple_eta σ,triple_eta f] at h

theorem place_frame (r : Vec) (hr : r ∈ allFrames) {x v : Vec} (hx : Site x) (hv : v ∈ V) :
    ∃ d, cell ⟨r,d⟩ v = x := by
  have good : ∀ w ∈ allFrames, ∀ z ∈ V, Site (act w z) := by
    unfold Site
    decide +kernel
  have ha := good _ hr _ hv
  generalize e : act r v = a at ha
  obtain ⟨x,y,z⟩ := x
  refine ⟨⟨(x-a.x)/2,(y-a.y)/2,(z-a.z)/2⟩,?_⟩
  simp only [cell,e,twice,add,Vec.mk.injEq,Site] at hx ha ⊢
  omega

end Chair.Spatial
