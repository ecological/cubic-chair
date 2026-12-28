import Chair.BallSteps
import ChairReal.BallRadial

/-!
# Geometry of the corner boxes

Use the center of the cube translated by all selected steps.
Along each axis the box extends half a unit in either direction, with one
extra unit toward the removed cube if that axis was selected. Its gauge is
the maximum of the three interval gauges. Intersecting with the union of the
selected central slabs gives the retained set. Taking the minimum of their
gauges implements that union.
-/

noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Set

def coord (a : Cell) : Fin 3 → ℤ := ![a.x, a.y, a.z]

def segment (a : ℤ) (x : ℝ) : Prop := (a : ℝ) ≤ x ∧ x ≤ (a : ℝ) + 1

/-- A closed Euclidean unit cube at the indicated integral lower corner. -/
def cube (a : Cell) : Set E3 := {x | ∀ i, segment (coord a i) (x i)}

/-- Physical union of a list of unit cubes, with all boundary points included. -/
def solid (cs : List Cell) : Set E3 := {x | ∃ a ∈ cs, x ∈ cube a}

theorem cube_compact (a : Cell) : IsCompact (cube a) := by
  let S : Fin 3 → Set ℝ := fun i => Icc (coord a i : ℝ) ((coord a i : ℝ) + 1)
  have hc := isCompact_pi_infinite (s := S) (fun _ => isCompact_Icc)
  have e : cube a = euclid '' {x : Fin 3 → ℝ | ∀ i, x i ∈ S i} := by
    ext x
    constructor
    · intro h
      exact ⟨euclid.symm x, h, euclid.apply_symm_apply _⟩
    · rintro ⟨x, h, rfl⟩
      exact h
  rw [e]
  exact hc.image euclid.continuous

theorem solid_cons (a : Cell) (cs : List Cell) : solid (a :: cs) = cube a ∪ solid cs := by
  ext x
  simp [solid]

theorem solid_compact (cs : List Cell) : IsCompact (solid cs) := by
  induction cs with
  | nil => simp [solid]
  | cons a t ih => rw [solid_cons]; exact (cube_compact a).union ih

def center (a d : Cell) : E3 :=
  euclid (fun i => (coord a i : ℝ) + (coord d i : ℝ) + 1 / 2)

def line (d : ℤ) (t : ℝ) : ℝ :=
  max (2 * t / (if d = -1 then 3 else 1)) (-(2 * t) / (if d = 1 then 3 else 1))

private theorem line_pos (d : ℤ) (t : ℝ) (ht : t ≠ 0) : 0 < line d t := by
  rcases lt_or_gt_of_ne ht with h | h
  · apply lt_max_of_lt_right
    exact div_pos (by linarith) (by split <;> norm_num)
  · apply lt_max_of_lt_left
    exact div_pos (by linarith) (by split <;> norm_num)

private theorem line_cont (d : ℤ) (i : Fin 3) : Continuous (fun x : E3 => line d (x i)) := by
  have h : Continuous (fun x : E3 => (2 : ℝ) * x i) :=
    continuous_const.mul (PiLp.continuous_apply _ _ _)
  exact (h.div_const _).max (h.neg.div_const _)

private theorem line_hom (d : ℤ) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    line d (r * t) = r * line d t := by
  unfold line
  rw [mul_max_of_nonneg _ _ hr.le, ← mul_div_assoc, ← mul_div_assoc,
    mul_left_comm (2 : ℝ) r, mul_neg]

def outer (d : Cell) : Radius where
  val x := Finset.univ.sup' Finset.univ_nonempty (fun i => line (coord d i) (x i))
  cont := Continuous.finset_sup'_apply (f := fun i (x : E3) => line (coord d i) (x i))
    Finset.univ_nonempty (fun i _ => line_cont _ _)
  zero := by
    apply Finset.sup'_eq_of_forall
    intro i _
    simp [line]
  pos := by
    intro x hn
    obtain ⟨i, hi⟩ := not_forall.mp (mt PiLp.ext hn)
    exact (line_pos (coord d i) (x i) hi).trans_le
      (Finset.le_sup' (fun j => line (coord d j) (x j)) (Finset.mem_univ i))
  hom := by
    intro r hr x
    rw [Finset.apply_sup'_eq_sup'_comp _ (fun y : ℝ => r * y)
      (fun u v => mul_max_of_nonneg u v hr.le)]
    apply Finset.sup'_congr _ rfl
    intro i _
    exact line_hom (coord d i) r hr (x i)

def active (d : Cell) : Finset (Fin 3) := Finset.univ.filter (fun i => coord d i ≠ 0)

theorem active_mem (d : Cell) (i : Fin 3) : i ∈ active d ↔ coord d i ≠ 0 := by
  simp [active]

theorem active_ne {d : Cell} (hd : d ≠ ⟨0,0,0⟩) : (active d).Nonempty := by
  by_contra h
  have eq (i : Fin 3) : coord d i = 0 :=
    by_contra fun h' => h ⟨i, (active_mem d i).mpr h'⟩
  have ex : d.x = 0 := eq 0
  have ey : d.y = 0 := eq 1
  have ez : d.z = 0 := eq 2
  exact hd (by cases d; simp_all)

def inner (d : Cell) (hd : (active d).Nonempty) : Radius where
  val x := max ((outer d).val x) ((active d).inf' hd (fun i => line 0 (x i)))
  cont := (outer d).cont.max (Continuous.finset_inf'_apply
    (f := fun i (x : E3) => line 0 (x i)) hd (fun i _ => line_cont _ _))
  zero := by
    rw [(outer d).zero]
    simp [line]
  pos x hx := lt_max_of_lt_left ((outer d).pos x hx)
  hom := by
    intro r hr x
    rw [mul_max_of_nonneg _ _ hr.le, (outer d).hom _ hr,
      Finset.apply_inf'_eq_inf'_comp _ (fun y : ℝ => r * y)
        (fun u v => mul_min_of_nonneg u v hr.le)]
    congr 1
    apply Finset.inf'_congr _ rfl
    intro i _
    exact line_hom 0 r hr (x i)

private def euclideanRadius : Radius where
  val x := ‖x‖
  cont := continuous_norm
  zero := norm_zero
  pos _ h := norm_pos_iff.mpr h
  hom _ hr x := norm_smul_of_nonneg hr.le x

private theorem line_zero (a : ℤ) (x : ℝ) :
    line 0 (x - ((a : ℝ) + 1 / 2)) ≤ 1 ↔ segment a x := by
  norm_num [line, max_le_iff, segment]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem center_coord (a d : Cell) (i : Fin 3) :
    center a d i = (coord a i : ℝ) + (coord d i : ℝ) + 1/2 := rfl

theorem outer_mem (a d : Cell) (x : E3) :
    x ∈ (outer d).body (center a d) ↔
      ∀ i, line (coord d i) (x i - center a d i) ≤ 1 := by
  change Finset.univ.sup' Finset.univ_nonempty
    (fun i => line (coord d i) (x i - center a d i)) ≤ 1 ↔ _
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_const]

theorem inner_mem (a d : Cell) (hd : (active d).Nonempty) (x : E3) :
    x ∈ (inner d hd).body (center a d) ↔ x ∈ (outer d).body (center a d) ∧
      ∃ i, coord d i ≠ 0 ∧ segment (coord a i + coord d i) (x i) := by
  change max ((outer d).val (x - center a d))
    ((active d).inf' hd (fun i => line 0 (x i - center a d i))) ≤ 1 ↔ _
  rw [max_le_iff, Finset.inf'_le_iff]
  refine and_congr_right fun _ => exists_congr fun i => ?_
  rw [active_mem, center_coord, ← Int.cast_add, line_zero]

theorem cube_ball (a : Cell) : Nonempty (↥(cube a) ≃ₜ ↥(Metric.closedBall (0 : E3) 1)) := by
  let d : Cell := ⟨0,0,0⟩
  have dc (i : Fin 3) : coord d i = 0 := by
    have : ∀ j, coord d j = 0 := by simp [Fin.forall_fin_succ, coord, d]
    exact this i
  have e : cube a = (outer d).body (center a d) := by
    ext x
    rw [outer_mem]
    simp only [cube, mem_setOf_eq, center_coord, dc, Int.cast_zero, add_zero, line_zero]
  have b : Metric.closedBall (0 : E3) 1 = euclideanRadius.body 0 := by
    ext x
    simp [Metric.mem_closedBall, Radius.body, euclideanRadius]
  have bound (x : E3) : (outer d).val x ≤ 2 * euclideanRadius.val x := by
    change Finset.univ.sup' Finset.univ_nonempty (fun i => line (coord d i) (x i)) ≤ _
    apply (Finset.sup'_le_iff _ _).mpr
    intro i _
    have hh := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs, abs_le] at hh
    rw [dc]
    norm_num [line, euclideanRadius, max_le_iff]
    constructor <;> linarith
  apply compact_equiv (cube_compact a)
    ((outer d).continuous_move euclideanRadius (center a d) 0 bound).continuousOn
  rw [e, b]
  exact (outer d).bij euclideanRadius _ _

end Chair.BallTopology
