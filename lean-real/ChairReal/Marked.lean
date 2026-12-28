import ChairReal.Ink
import ChairReal.EuclideanSymmetry

/-!
# Symmetries of the marked partition in three-space

An object is a pair of sets, the closed solid and the subset carrying ink.
The action carries both sets together. Erasing ink gives rigidity, after
which injectivity on proper representatives identifies the marked action.
-/

noncomputable section
namespace Chair.Spatial.RealSpace
open Chair.Orthant Chair.Dissection Chair.Panels Chair.Census Set
open Chair.Rotations (rotations)

def carry (e : E3 ≃ᵢ E3) (X : Picture) : Picture := (e '' X.1, e '' X.2)

def painted (H : Cube ℝ → Prop) : Set Picture :=
  (fun a => (tile a, placement a '' ink)) '' {a | H a}

def decorated (F : Family) : Set Picture :=
  (fun e : E3 ≃ᵢ E3 => (e '' shape, e '' ink)) '' F

def PreservesMarks (F : Family) (e : E3 ≃ᵢ E3) : Prop :=
  carry e '' decorated F = decorated F

theorem decorated_eq (F : Family) : decorated F = painted (frames F) := by
  ext X
  simp only [decorated, painted, mem_image, placement_bijective.2.exists, frames, tile,
    mem_setOf_eq]

theorem erase (H : Cube ℝ → Prop) (e : E3 ≃ᵢ E3)
    (h : carry e '' painted H = painted H) : Set.image e '' tiles H = tiles H := by
  have eq : Prod.fst '' painted H = tiles H := by
    rw [painted, Set.image_image]
    rfl
  rw [← eq, Set.image_image]
  have t := congrArg (Set.image Prod.fst) h
  rw [Set.image_image] at t
  exact t

theorem painted_grid {H : Cube ℝ → Prop} (reg : ∀ a, H a → ∃ p, RepresentsPose a p) :
    painted H = picture '' {p | Registered H p} := by
  ext X
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨p,hp⟩ := reg _ ha
    refine ⟨_,⟨a,ha,p,hp,rfl⟩,?_⟩
    rw [picture_proper, picture, world_eq hp]
    rfl
  · rintro ⟨_,⟨a,ha,p,hp,rfl⟩,rfl⟩
    refine ⟨a,ha,?_⟩
    rw [picture_proper, picture, world_eq hp]
    rfl

theorem carry_grid {e : E3 ≃ᵢ E3} {g : Pose} (he : inCoords e = gridMotion g) (p : Pose) :
    carry e (picture p) = picture (properPose (composePose g p)) := by
  have comp : (fun x => e (world p x)) = world (composePose g p) := by
    funext x
    apply euclid.symm.injective
    change inCoords e (gridMotion p (euclid.symm x)) = euclid.symm (world _ x)
    rw [he, world, euclid.symm_apply_apply, gridMotion_compose]
  rw [picture_proper]
  simp only [carry, picture, Set.image_image, comp]

theorem marked_grid_iff {H : Cube ℝ → Prop} (reg : ∀ a, H a → ∃ p, RepresentsPose a p)
    {e : E3 ≃ᵢ E3} {g : Pose} (hg : g.h ∈ allFrames) (he : inCoords e = gridMotion g) :
    carry e '' painted H = painted H ↔ MarkedSym (Registered H) g := by
  let U := {p | Registered H p}
  let A := fun p => properPose (composePose g p)
  let R := {p : Pose | p.h ∈ rotations}
  have inj : R.InjOn picture := fun _ hx _ hy eq => picture_inj hx hy eq
  have rot : U ⊆ R := fun _ h => registered_rotation h
  have rot' : A '' U ⊆ R := by
    rintro _ ⟨p,hp,rfl⟩
    exact proper_frame (signed_product _ hg _ (regSigned hp))
  have act : carry e '' (picture '' U) = picture '' (A '' U) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr' (carry_grid he)
  rw [painted_grid reg, act, inj.image_eq_image_iff rot' rot, MarkedSym, and_iff_right hg]
  exact eq_comm.trans Set.ext_iff

theorem marked_chart_iff {H : Cube ℝ → Prop} (reg : ∀ a, H a → ∃ p, RepresentsPose a p)
    (grid : GridTiling rotations binaryBetween (Registered H)) (e : E3 ≃ᵢ E3) :
    carry e '' painted H = painted H ↔ ∃ g, MarkedSym (Registered H) g ∧
      inCoords e = gridMotion g := by
  constructor
  · intro h
    have bare := (tile_symmetry_iff H e).mp (erase H e h)
    obtain ⟨g,hg,he⟩ := bare.grid reg grid
    exact ⟨g,(marked_grid_iff reg hg he).mp h,he⟩
  · rintro ⟨g,hg,he⟩
    exact (marked_grid_iff reg hg.1 he).mpr hg

theorem painted_seedFamily (s : Cube ℝ) (H : Cube ℝ → Prop) :
    painted (seedFamily s H) = carry (placement s).symm '' painted H := by
  have t (a : Cube ℝ) : (tile (toSeed s a), placement (toSeed s a) '' ink) =
      carry (placement s).symm (tile a, placement a '' ink) := by
    rw [tile_toSeed, placement_toSeed, carry, Set.image_image]
    rfl
  ext X
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,(t a).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,t a⟩

theorem carry_injective (e : E3 ≃ᵢ E3) : Function.Injective (carry e) := by
  intro x y eq
  exact Prod.ext (e.injective.image_injective (congrArg Prod.fst eq))
    (e.injective.image_injective (congrArg Prod.snd eq))

theorem marked_correspondence (F : Family) {s : Cube ℝ}
    (chart : CompleteChart (seedFamily s (frames F))) (e : E3 ≃ᵢ E3) :
    PreservesMarks F e ↔ ∃ g, MarkedSym (Registered (seedFamily s (frames F))) g ∧
      inCoords (conjugate (placement s).symm e) = gridMotion g := by
  rw [PreservesMarks, decorated_eq, ← marked_chart_iff chart.1 chart.2.1, painted_seedFamily]
  symm
  apply stabilizer_iff (carry_injective _)
  intro X
  simp only [carry, Set.image_image, conjugate_apply]

theorem marked_symmetries (F : Family) (h : EuclideanTiling F) :
    (∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ (∀ e, e ∈ es ↔ PreservesMarks F e) ∧
      es.length ≤ 16) ∧
    (∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ (∀ e, e ∈ es ↔ PreservesMarks F e ∧ Proper e) ∧
      es.length ≤ 8) := by
  obtain ⟨s, _, chart, _⟩ := (registration F h).1
  exact marked_bounds_of_iff chart.2.1 (placement s).symm (marked_correspondence F chart)

theorem seed_marked_symmetries :
    (∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ (∀ e, e ∈ es ↔ PreservesMarks seed e) ∧
      es.length = 16) ∧
    (∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ (∀ e, e ∈ es ↔ PreservesMarks seed e ∧ Proper e) ∧
      es.length = 8) := by
  apply seed_marked_of_iff
  intro e
  have reg : ∀ a, Realized ℝ limitTiling a → ∃ p, RepresentsPose a p :=
    fun _ ⟨p,_,ap⟩ => ⟨p,ap⟩
  have eq := registered_realized ℝ seed_tiling.1
  have grid : GridTiling rotations binaryBetween (Registered (Realized ℝ limitTiling)) := by
    rw [eq]
    exact seed_tiling.1
  rw [PreservesMarks, decorated_eq, seed_frames, marked_chart_iff reg grid, eq]

end Chair.Spatial.RealSpace
