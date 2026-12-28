import Chair.BallTest
import ChairReal.BallRealization

/-!
# Forced grid neighbors of an arbitrary Euclidean polycube tiling

Subdivide each isometric copy into its actual unit cubes, retaining the
labels. The corner theorem applies to this family without knowing any of
its frames. Recover the pose of an entire tile from one of its cubes by
temporarily placing the origin at that cube's upper corner. In this frame
the cube is precisely the all-negative part of the seven-cube model.
-/

noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Chair.Spatial Chair.Census
open Chair.Dissection hiding coord
open Chair.Rotations Chair.Orthant Chair.Panels Set

private def upper (f : E3 ≃ᵢ E3) (a : Cell) : Cube ℝ :=
  let c := placements.symm f
  {c with p := fun i => c.p i - (coord a i : ℝ) - 1}

private def piece (f : E3 ≃ᵢ E3) (a : Cell) : Cube ℝ :=
  part (upper f a) ⟨-1,-1,-1⟩

private theorem upper_coord (f : E3 ≃ᵢ E3) (a : Cell) (x : Ray ℝ) (i : Fin 3) :
    (upper f a).coord x i = f.symm (euclid x) i - (coord a i : ℝ) - 1 := by
  have e : (placements.symm f).coord x i = f.symm (euclid x) i := by
    change (placement (placements.symm f)).symm (euclid x) i = _
    rw [show placement (placements.symm f) = f from placements.apply_symm_apply f]
  rw [← e]
  simp only [upper, Cube.coord]
  ring

private theorem piece_coord (f : E3 ≃ᵢ E3) (a : Cell) (x : Ray ℝ) (i : Fin 3) :
    (piece f a).coord x i = f.symm (euclid x) i - (coord a i : ℝ) := by
  have h : component ⟨-1,-1,-1⟩ i = -1 := by simp [component]
  have e := upper_coord f a x i
  simp only [piece, part, Cube.coord, h, if_true] at e ⊢
  linarith

private theorem piece_contains (f : E3 ≃ᵢ E3) (a : Cell) (x : Ray ℝ) :
    (piece f a).contains x ↔ f.symm (euclid x) ∈ cube a := by
  change (∀ i, _ ∧ _) ↔ ∀ i, segment (coord a i) _
  apply forall_congr'
  intro i
  rw [piece_coord, segment]
  constructor <;> intro h <;> constructor <;> linarith

private theorem piece_open {f : E3 ≃ᵢ E3} {a : Cell} {x : Ray ℝ} {L : List Cell}
    (ha : a ∈ L) (h : (piece f a).inside x) : euclid x ∈ interior (f '' solid L) := by
  let U := ⋂ i, {y : E3 | f.symm y i ∈ Ioo (coord a i : ℝ) ((coord a i : ℝ) + 1)}
  have op : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((EuclideanSpace.proj i).continuous.comp f.symm.continuous)
  have sub : U ⊆ f '' solid L := by
    intro y hy
    refine ⟨_,⟨a,ha,?_⟩,f.apply_symm_apply y⟩
    intro i
    have b := Set.mem_iInter.mp hy i
    exact ⟨b.1.le,b.2.le⟩
  apply interior_maximal sub op
  apply Set.mem_iInter.mpr
  intro i
  have b := h i
  rw [piece_coord] at b
  change (coord a i : ℝ) < f.symm (euclid x) i ∧ f.symm (euclid x) i < (coord a i : ℝ) + 1
  constructor <;> linarith

private theorem same_piece {f : E3 ≃ᵢ E3} {a b : Cell} {x : Ray ℝ}
    (ha : (piece f a).inside x) (hb : (piece f b).inside x) : a = b := by
  have eq (i) : coord a i = coord b i := by
    have h := ha i
    have k := hb i
    rw [piece_coord] at h k
    have lo : coord a i < coord b i + 1 := by
      apply (Int.cast_lt (R := ℝ)).mp
      push_cast
      linarith
    have hi : coord b i < coord a i + 1 := by
      apply (Int.cast_lt (R := ℝ)).mp
      push_cast
      linarith
    omega
  exact (Cell.mk.injEq ..).mpr ⟨eq 0, eq 1, eq 2⟩

private def pieces (L : List Cell) (F : Family) (c : Cube ℝ) : Prop :=
  ∃ f ∈ F, ∃ a ∈ L, piece f a = c

variable {L : List Cell} {F : Family}

private theorem piece_cover (h : tiles L F) : CoversSpace (pieces L F) := by
  intro x
  obtain ⟨f,hf,y,⟨a,ha,hy⟩,e⟩ := h.1 (euclid x)
  refine ⟨_,⟨f,hf,a,ha,rfl⟩,(piece_contains f a x).mpr ?_⟩
  rwa [← e, f.symm_apply_apply]

private theorem piece_sep (h : tiles L F) : DisjointCubes (pieces L F) := by
  rintro _ ⟨f,hf,a,ha,rfl⟩ _ ⟨g,hg,b,hb,rfl⟩ ne x u v
  by_cases e : f = g
  · subst g
    exact ne (congrArg (piece f) (same_piece u v))
  · exact Set.disjoint_left.mp (h.2 f hf g hg e) (piece_open ha u) (piece_open hb v)

/-- Translation from the original cell coordinates to a frame in which
the chosen cell has upper corner zero. -/
private def shift (a : Cell) : Pose :=
  ⟨identity,⟨-a.x-1,-a.y-1,-a.z-1⟩⟩

private theorem shift_site (a : Cell) : cell (shift a) (index a) = ⟨-1,-1,-1⟩ := by
  change add (twice ⟨-a.x-1,-a.y-1,-a.z-1⟩) (index a) = _
  simp only [twice,index,add,Vec.mk.injEq]
  omega

private theorem shift_action (a : Cell) (x : Ray ℝ) (i : Fin 3) :
    gridMotion (shift a) x i = x i - (coord a i : ℝ) - 1 := by
  have e := motionCoord (g := shift a) (show identity ∈ allFrames by decide +kernel) x i
  have ax : poseAxis (shift a).h i = i :=
    (show ∀ j, poseAxis identity j = j by decide) i
  have fl : poseFlip (shift a).h i = false :=
    (show ∀ j, poseFlip identity j = false by decide) i
  rw [ax, fl, if_neg (by decide : false ≠ true)] at e
  rw [e]
  have ec : component (shift a).d i = -coord a i - 1 := by
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> rfl
  rw [gridPoint,ec]
  push_cast
  ring

private theorem one_piece {f : E3 ≃ᵢ E3} {a : Cell} {z : Vec} (hz : Site z)
    (hit : AtCell (piece f a) (lower ℝ z)) :
    ∃ p, p.h ∈ allFrames ∧ inCoords f = gridMotion p ∧ cell p (index a) = z := by
  obtain ⟨p,hp,h⟩ := register_one (a := upper f a) (v := ⟨-1,-1,-1⟩) hz (by decide) hit
  refine ⟨composePose p (shift a), ?_, ?_, by rw [compose_cell,shift_site,h]⟩
  · have e : act p.h identity = p.h :=
      (show ∀ r ∈ allFrames, act r identity = r by decide +kernel) _ hp.1
    change act p.h identity ∈ allFrames
    rw [e]
    exact hp.1
  · funext x
    rw [gridMotion_compose, ← hp.seedInv_eq, ← seedInv_coord (upper f a) (inCoords f x)]
    apply congrArg (seedInv (upper f a))
    funext i
    rw [upper_coord,shift_action,inCoords,euclid.apply_symm_apply,f.symm_apply_apply]
    rfl

private theorem lower_index (a : Cell) (i : Fin 3) :
    lower ℝ (index a) i = coord a i := by
  have e : component (index a) i / 2 = coord a i := by
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;>
      simp [component,index,coord] <;> omega
  rw [lower,e]

private theorem placed_piece {f : E3 ≃ᵢ E3} {p : Pose}
    (hp : p.h ∈ allFrames) (hf : inCoords f = gridMotion p) (a : Cell) :
    AtCell (piece f a) (lower ℝ (cell p (index a))) := by
  apply coords_cell (σ := poseAxis p.h) (signedRows _ hp).1 (poseFlip p.h)
  intro i x
  let y := inCoords f.symm x
  have e : x = gridMotion p y := by
    rw [← hf]
    simp only [y,inCoords,euclid.apply_symm_apply,f.apply_symm_apply,euclid.symm_apply_apply]
  rw [piece_coord,lowerMotion hp (index_site a),lower_index]
  change y i - _ = _
  rw [e, motionCoord hp]
  split <;> ring

/-- A pose is registered in a chart when its grid motion is present in
the chart. The chart may still contain other isometries. -/
def onGrid (F : Family) (p : Pose) : Prop :=
  p.h ∈ allFrames ∧ ∃ f ∈ F, inCoords f = gridMotion p

def occupiedCell (L : List Cell) (F : Family) (x : Vec) : Prop :=
  ∃ p, onGrid F p ∧ ∃ a ∈ L, cell p (index a) = x

private theorem grid_cell {x : Vec} (hx : Site x) :
    occupiedCell L F x ↔ HasCell (pieces L F) (lower ℝ x) := by
  constructor
  · rintro ⟨p,⟨hp,f,hf,e⟩,a,ha,rfl⟩
    exact ⟨_,⟨f,hf,a,ha,rfl⟩,placed_piece hp e a⟩
  · rintro ⟨_,⟨f,hf,a,ha,rfl⟩,hit⟩
    obtain ⟨p,hp,e,cellEq⟩ := one_piece hx hit
    exact ⟨p,⟨hp,f,hf,e⟩,a,ha,cellEq⟩

/-- Three face neighbors on distinct axes suffice, even in an arbitrary
tiling with other tiles at unknown frames and translations. -/
theorem three_neighbors (h : tiles L F) (x : Vec) (hx : Site x)
    (adj : ∀ n ∈ normals, occupiedCell L F (add x (twice n)) ∨
      occupiedCell L F (sub x (twice n))) :
    occupiedCell L F x := by
  apply (grid_cell hx).mpr
  apply corner_transport corner_at_origin _ (piece_sep h) (piece_cover h) x
  intro n hn
  rcases adj n hn with k | k
  · exact .inl ((grid_cell (by simp only [Site,add,twice] at hx ⊢; omega)).mp k)
  · exact .inr ((grid_cell (by simp only [Site,sub,add,twice] at hx ⊢; omega)).mp k)

theorem grid_separation (h : tiles L F) {p q : Pose} (hp : onGrid F p) (hq : onGrid F q)
    {a b : Cell} (ha : a ∈ L) (hb : b ∈ L)
    (eq : cell p (index a) = cell q (index b)) : p = q ∧ a = b := by
  obtain ⟨fp,f,hf,ef⟩ := hp
  obtain ⟨fq,g,hg,eg⟩ := hq
  let x : Ray ℝ := fun i => lower ℝ (cell p (index a)) i + 1/2
  have inside : ∀ i, lower ℝ (cell p (index a)) i < x i ∧
      x i < lower ℝ (cell p (index a)) i + 1 := by
    intro i
    unfold x
    constructor <;> linarith
  have k := ((placed_piece fp ef a).2 x).mpr inside
  have j := ((placed_piece fq eg b).2 x).mpr (eq ▸ inside)
  have same : f = g := by
    by_contra ne
    exact Set.disjoint_left.mp (h.2 f hf g hg ne) (piece_open ha k) (piece_open hb j)
  subst g
  exact ⟨gridMotion_inj fp fq (ef.symm.trans eg),same_piece k j⟩

/-- Choose any Euclidean copy as root. -/
def rebase (F : Family) (s : E3 ≃ᵢ E3) : Family :=
  (fun f : E3 ≃ᵢ E3 => f.trans s.symm) '' F

theorem rebase_tiles (h : tiles L F) (s : E3 ≃ᵢ E3) : tiles L (rebase F s) := by
  constructor
  · intro x
    obtain ⟨f,hf,y,hy,eq⟩ := h.1 (s x)
    exact ⟨_,⟨f,hf,rfl⟩,y,hy,by rw [IsometryEquiv.trans_apply,eq,s.symm_apply_apply]⟩
  · rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ ne
    have e (a : E3 ≃ᵢ E3) : (a.trans s.symm) '' solid L = s.toHomeomorph ⁻¹' (a '' solid L) := by
      ext x
      change _ ↔ s x ∈ a '' solid L
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y,hy,(s.apply_symm_apply _).symm⟩
      · rintro ⟨y,hy,eq⟩
        exact ⟨y,hy,by rw [IsometryEquiv.trans_apply,eq,s.symm_apply_apply]⟩
    rw [e,e,← Homeomorph.preimage_interior,← Homeomorph.preimage_interior]
    exact Disjoint.preimage _ (h.2 _ hf _ hg (fun eq => ne (by rw [eq])))

open Chair.Contacts (root)

private theorem root_motion (s : E3 ≃ᵢ E3) : inCoords (s.trans s.symm) = gridMotion root := by
  funext x i
  have e := motionCoord (g := root) (by decide +kernel) x i
  have ax : poseAxis root.h i = i := (show ∀ j, poseAxis root.h j = j by decide) i
  have fl : poseFlip root.h i = false := (show ∀ j, poseFlip root.h j = false by decide) i
  rw [ax,fl] at e
  rw [e]
  simp [inCoords,gridPoint,root,component]

theorem root_registered {s : E3 ≃ᵢ E3} (hs : s ∈ F) : onGrid (rebase F s) root :=
  ⟨by decide +kernel,_,⟨s,hs,rfl⟩,root_motion s⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem demand_table :
    demands.length = 7 ∧ demands.Nodup ∧ ∀ d ∈ demands, d ∉ paper ∧
      ∀ n ∈ normals, (∃ a ∈ paper, index a = add (index d) (twice n)) ∨
        ∃ a ∈ paper, index a = sub (index d) (twice n) := by
  decide +kernel

private theorem root_site (x : Vec) : cell root x = x := by
  change add (twice ⟨0,0,0⟩) x = x
  simp [add,twice]

private theorem index_inj {a b : Cell} (e : index a = index b) : a = b := by
  simp only [index, Vec.mk.injEq] at e
  apply (Cell.mk.injEq ..).mpr
  omega

/-- In the coordinates of any chosen tile, each demand is met by a
unique other copy occupying the whole missing cube. Its *entire*
placement belongs to the signed grid, and none of its 56 cubes can
coincide with one of the root's cubes. -/
theorem cavity (h : tiles paper F) {s : E3 ≃ᵢ E3} (hs : s ∈ F)
    {d : Cell} (hd : d ∈ demands) :
    ∃ f ∈ F, f ≠ s ∧ ∃ p, p.h ∈ allFrames ∧
      inCoords (f.trans s.symm) = gridMotion p ∧
      (∃ a ∈ paper, cell p (index a) = index d) ∧
      (∀ a ∈ paper, ∀ b ∈ paper, cell p (index a) ≠ index b) ∧
      (∀ q, onGrid (rebase F s) q → ∀ a ∈ paper, cell q (index a) = index d → q = p) := by
  have t := rebase_tiles h s
  have r := root_registered hs
  have occ : occupiedCell paper (rebase F s) (index d) := by
    apply three_neighbors t _ (index_site d)
    intro n hn
    rcases (demand_table.2.2 d hd).2 n hn with ⟨a,ha,e⟩ | ⟨a,ha,e⟩
    · exact .inl ⟨root,r,a,ha,(root_site _).trans e⟩
    · exact .inr ⟨root,r,a,ha,(root_site _).trans e⟩
  obtain ⟨p,hp,a,ha,eq⟩ := occ
  have ne : p ≠ root := by
    rintro rfl
    rw [root_site] at eq
    exact (demand_table.2.2 d hd).1 (index_inj eq ▸ ha)
  obtain ⟨_,⟨f,hf,rfl⟩,ef⟩ := hp.2
  refine ⟨f,hf,?_,p,hp.1,ef,⟨a,ha,eq⟩,?_,?_⟩
  · rintro rfl
    exact ne (gridMotion_inj hp.1 r.1 (ef.symm.trans (root_motion f)))
  · intro u hu v hv ev
    exact ne (grid_separation t hp r hu hv (ev.trans (root_site _).symm)).1
  · intro q hq u hu e
    exact (grid_separation t hq hp hu ha (e.trans eq.symm)).1

/-- The seven demands hold at *every* registered tile in a fixed chart.
This formulation keeps all witnesses in one common packing. -/
theorem grid_demands (h : tiles paper F) {p : Pose} (hp : onGrid F p)
    {d : Cell} (hd : d ∈ demands) :
    ∃ q, onGrid F q ∧ q ≠ p ∧ ∃ a ∈ paper, cell q (index a) = cell p (index d) := by
  obtain ⟨fp,s,hs,es⟩ := hp
  obtain ⟨f,hf,ne,r,hr,er,⟨a,ha,e⟩,_⟩ := cavity h hs hd
  have eq : inCoords f = gridMotion (composePose p r) := by
    funext x
    rw [gridMotion_compose,← es,← er]
    simp only [inCoords,euclid.apply_symm_apply,IsometryEquiv.trans_apply,s.apply_symm_apply]
  refine ⟨_,⟨signed_product _ fp _ hr,f,hf,eq⟩,?_,a,ha,by rw [compose_cell,e]⟩
  intro ep
  rw [ep] at eq
  exact ne (inCoords_injective (eq.trans es.symm))

end Chair.BallTopology
