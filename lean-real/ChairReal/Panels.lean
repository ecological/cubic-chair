import Chair.FacePatch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# The topology of a real chair and its square panels

The core works with open coordinate boxes. Here the underlying function space
has its usual finite product topology. We take a panel's relative interior
in its own supporting plane, using the induced topology.
-/

namespace Chair.Spatial.RealSpace
open Chair.Orthant Filter Set
open scoped Topology

theorem near_iff (P : Ray ℝ → Prop) (x : Ray ℝ) :
    Near P x ↔ x ∈ interior {y | P y} := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · rintro ⟨l, h, hx, sub⟩
    have op : IsOpen (⋂ i, {y : Ray ℝ | y i ∈ Ioo (l i) (h i)}) :=
      isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
    exact mem_of_superset (op.mem_nhds (mem_iInter.mpr hx))
      fun y hy => sub y (mem_iInter.mp hy)
  · intro hx
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hx
    refine ⟨fun i => x i - r, fun i => x i + r,
      fun i => ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩, ?_⟩
    intro y hy
    apply sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, abs_lt]
    have h : x i - r < y i ∧ y i < x i + r := hy i
    constructor <;> linarith

theorem closed_iff (P : Ray ℝ → Prop) :
    Closed P ↔ IsClosed {x | P x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  exact forall_congr' fun x => imp_congr_right fun _ =>
    (near_iff (fun y => ¬ P y) x).trans mem_interior_iff_mem_nhds

def supportPlane (c : Cube ℝ) (i : Fin 3) (b : Bool) : Set (Ray ℝ) :=
  {x | c.coord x i = if b then 1 else 0}

def panel (c : Cube ℝ) (i : Fin 3) (b : Bool) : Set (Ray ℝ) :=
  {x | x ∈ supportPlane c i b ∧ ∀ j, j ≠ i → c.coord x j ∈ Icc (0 : ℝ) 1}

theorem coord_continuous (c : Cube ℝ) (i : Fin 3) :
    Continuous (fun x => c.coord x i) := by
  unfold Cube.coord dot
  fun_prop

theorem panel_closed (c : Cube ℝ) (i : Fin 3) (b : Bool) : IsClosed (panel c i b) := by
  have eq : panel c i b = supportPlane c i b ∩
      ⋂ j, ⋂ (_ : j ≠ i), {x | c.coord x j ∈ Icc (0 : ℝ) 1} := by
    ext x
    simp [panel]
  rw [eq]
  exact (isClosed_eq (coord_continuous c i) continuous_const).inter
    (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_Icc.preimage (coord_continuous c j))

private theorem small_moves {U : Set (Ray ℝ)} {x : Ray ℝ} (h : U ∈ 𝓝 x) (d : Ray ℝ) :
    ∃ t : ℝ, 0 < t ∧ move x d t ∈ U ∧ move x d (-t) ∈ U := by
  obtain ⟨l, r, hx, sub⟩ := (near_iff (fun y => y ∈ U) x).mpr
    (mem_interior_iff_mem_nhds.mpr h)
  have stay (v : Ray ℝ) : Along (fun t => Box l r (move x v t)) :=
    along_three (P := fun i t => l i < x i + v i * t ∧ x i + v i * t < r i)
      (fun i => along_interval (hx i).1 (hx i).2 _)
  obtain ⟨t, ht, ha, hb⟩ := ((stay d).both (stay (-d))).witness
  refine ⟨t, ht, sub _ ha, ?_⟩
  have eq : move x d (-t) = move x (-d) t := by
    funext i
    simp [move]
  exact eq.symm ▸ sub _ hb

/-- A relative neighborhood is exactly a point strictly between the four edges.
For the reverse implication, move a little in both directions of each free row. -/
theorem face_iff_within (c : Cube ℝ) (i : Fin 3) (b : Bool) (x : Ray ℝ) :
    FaceInterior c i b x ↔
      x ∈ supportPlane c i b ∧ panel c i b ∈ 𝓝[supportPlane c i b] x := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  constructor
  · rintro ⟨hx, h⟩
    let U := ⋂ j, ⋂ (_ : j ≠ i), {y | c.coord y j ∈ Ioo (0 : ℝ) 1}
    have op : IsOpen U := isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_Ioo.preimage (coord_continuous c j)
    refine ⟨hx, U, op.mem_nhds (mem_iInter.mpr fun j => mem_iInter.mpr (h j)), ?_⟩
    rintro y ⟨hy, hp⟩
    exact ⟨hp, fun j hj => Ioo_subset_Icc_self (mem_iInter.mp (mem_iInter.mp hy j) hj)⟩
  · rintro ⟨hx, U, hu, sub⟩
    refine ⟨hx, ?_⟩
    intro j hj
    have fixed (t : ℝ) : move x (c.A j) t ∈ supportPlane c i b := by
      change c.coord (move x (c.A j) t) i = _
      rw [coord_move, c.orth, if_neg (Ne.symm hj), zero_mul, add_zero]
      exact hx
    obtain ⟨t, ht, ha, hb⟩ := small_moves hu (c.A j)
    have a := (sub ⟨ha, fixed t⟩).2 j hj
    have d := (sub ⟨hb, fixed (-t)⟩).2 j hj
    simp only [mem_Icc, coord_move, c.orth j j, if_true, one_mul] at a d
    constructor <;> linarith

/-- The literal interior in the subspace topology of the supporting plane. -/
theorem face_iff_interior (c : Cube ℝ) (i : Fin 3) (b : Bool)
    (x : supportPlane c i b) :
    FaceInterior c i b x ↔ x ∈ interior (Subtype.val ⁻¹' panel c i b :
      Set (supportPlane c i b)) := by
  rw [face_iff_within, and_iff_right x.property, mem_interior_iff_mem_nhds,
    nhds_subtype_eq_comap_nhdsWithin, Filter.mem_comap]
  constructor
  · exact fun h => ⟨_, h, Subset.rfl⟩
  · rintro ⟨U, hU, sub⟩
    exact mem_of_superset (inter_mem hU self_mem_nhdsWithin)
      fun y hy => sub (a := ⟨y, hy.2⟩) hy.1

end Chair.Spatial.RealSpace
