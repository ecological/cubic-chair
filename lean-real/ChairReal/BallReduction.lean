import ChairReal.BallGeometry

/-!
# From the 55 certified deletions to the Euclidean 3-ball

A cube outside the elementary box can only meet its boundary. The contact
test of the certificate makes this overlap a subset of the retained part.
There the two gauges are both one, so radial rescaling fixes the overlap.
-/
noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Set

private def Inside (a d b : Cell) : Prop :=
  ∀ i, coord b i = coord a i ∨ coord b i = coord a i + coord d i

private theorem box_iff (a d b : Cell) : b ∈ box a d ↔ Inside a d b := by
  let c (i : Int) := if i = 0 then [0] else [0,i]
  have cc (i k : ℤ) : k ∈ c i ↔ k = 0 ∨ k = i := by
    by_cases h : i = 0 <;> simp [c,h]
  change b ∈ (c d.x).flatMap (fun i => (c d.y).flatMap (fun j =>
    (c d.z).map (fun k => Cell.mk (a.x+i) (a.y+j) (a.z+k)))) ↔ _
  simp only [List.mem_flatMap, List.mem_map, cc]
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,rfl⟩
    simp [Inside, Fin.forall_fin_succ, coord]
    omega
  · intro h
    have hx : b.x = a.x ∨ b.x = a.x + d.x := h 0
    have hy : b.y = a.y ∨ b.y = a.y + d.y := h 1
    have hz : b.z = a.z ∨ b.z = a.z + d.z := h 2
    refine ⟨b.x - a.x, by omega, b.y - a.y, by omega, b.z - a.z, by omega, ?_⟩
    simp

private theorem coord_ext {a b : Cell} (e : ∀ i, coord a i = coord b i) : a = b := by
  have hx : a.x = b.x := e 0
  have hy : a.y = b.y := e 1
  have hz : a.z = b.z := e 2
  cases a; cases b; simp_all

private theorem direction {a d : Cell} {rest : List Cell} (h : CanDelete a d rest) :
    ∀ i, coord d i = -1 ∨ coord d i = 0 ∨ coord d i = 1 := by
  obtain ⟨_, hx, kx, hy, ky, hz, kz, _⟩ := h
  simp [coord, Fin.forall_fin_succ]
  omega

private theorem line_iff (a d : ℤ) (x : ℝ) (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    line d (x - ((a : ℝ) + (d : ℝ) + 1/2)) ≤ 1 ↔ segment a x ∨ segment (a + d) x := by
  rcases hd with rfl | rfl | rfl
  · norm_num [line, max_le_iff, segment]
    constructor
    · intro h
      rcases le_total x (a : ℝ) with hh | hh
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    · rintro (h | h) <;> constructor <;> linarith
  · norm_num [line, max_le_iff, segment]
    constructor <;> intro h <;> constructor <;> linarith
  · norm_num [line, max_le_iff, segment]
    constructor
    · intro h
      rcases le_total x ((a : ℝ)+1) with hh | hh
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · rintro (h | h) <;> constructor <;> linarith

private theorem strict_line (a d b : ℤ) (x : ℝ) (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (h : line d (x - ((a : ℝ) + (d : ℝ) + 1/2)) < 1)
    (hb : segment b x) : b = a ∨ b = a + d := by
  unfold segment at hb
  have bounds (l u : ℤ) (hl : (l : ℝ) < x) (hu : x < (u : ℝ)+1) : l ≤ b ∧ b ≤ u := by
    have hl' : (l : ℝ) < ((b+1 : ℤ) : ℝ) := by push_cast; linarith
    have hu' : (b : ℝ) < ((u+1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at hl' hu'
    omega
  rcases hd with rfl | rfl | rfl <;> norm_num [line, max_lt_iff] at h
  · have := bounds (a-1) a (by push_cast; linarith) (by linarith)
    omega
  · have := bounds a a (by linarith) (by linarith)
    omega
  · have := bounds a (a+1) (by linarith) (by push_cast; linarith)
    omega

private theorem contact {a b : Cell} {x : E3} (ha : x ∈ cube a) (hb : x ∈ cube b) :
    Touch a b := by
  have all (i : Fin 3) : -1 ≤ coord b i - coord a i ∧ coord b i - coord a i ≤ 1 := by
    have H := ha i
    have K := hb i
    unfold segment at H K
    have lo : ((-1 : ℤ) : ℝ) ≤ ((coord b i - coord a i : ℤ) : ℝ) := by push_cast; linarith
    have hi : ((coord b i - coord a i : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨Int.cast_le.mp lo, Int.cast_le.mp hi⟩
  exact ⟨(all 0).1, (all 0).2, (all 1).1, (all 1).2, all 2⟩

private theorem onFace {a d b : Cell} (h : OnFace a d b) :
    ∃ i, coord d i ≠ 0 ∧ coord b i = coord a i + coord d i := by
  rcases h with ⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩
  · exact ⟨0,h, show b.x = a.x + d.x by omega⟩
  · exact ⟨1,h, show b.y = a.y + d.y by omega⟩
  · exact ⟨2,h, show b.z = a.z + d.z by omega⟩

private theorem outer_iff {a d : Cell} {rest : List Cell} (h : CanDelete a d rest)
    (x : E3) : x ∈ (outer d).body (center a d) ↔
      ∀ i, segment (coord a i) (x i) ∨ segment (coord a i + coord d i) (x i) := by
  rw [outer_mem]
  exact forall_congr' fun i => line_iff _ _ _ (direction h i)

private theorem choose_cell {a d : Cell} {rest : List Cell} (h : CanDelete a d rest)
    {x : E3} (hx : x ∈ (outer d).body (center a d)) :
    ∃ b ∈ box a d, x ∈ cube b ∧
      ∀ i, segment (coord a i + coord d i) (x i) → coord b i = coord a i + coord d i := by
  classical
  let f (i : Fin 3) := if segment (coord a i + coord d i) (x i)
    then coord a i + coord d i else coord a i
  let b := Cell.mk (f 0) (f 1) (f 2)
  have e : ∀ i, coord b i = f i := by
    simp only [Fin.forall_fin_succ]
    exact ⟨rfl,rfl,rfl,fun j => Fin.elim0 j⟩
  refine ⟨b, (box_iff a d b).mpr ?_, ?_, ?_⟩
  · intro i
    rw [e]
    unfold f
    split <;> simp
  · intro i
    rw [e]
    unfold f
    split
    · assumption
    · exact ((outer_iff h x).mp hx i).resolve_right (by assumption)
  · intro i hi
    rw [e, show f i = _ from if_pos hi]


private theorem inner_sub {a d : Cell} {rest : List Cell} (h : CanDelete a d rest)
    (hd : (active d).Nonempty) : (inner d hd).body (center a d) ⊆ solid rest := by
  intro x hx
  obtain ⟨hx,i,hi,hs⟩ := (inner_mem a d hd x).mp hx
  obtain ⟨b,hb,bx,e⟩ := choose_cell h hx
  obtain ⟨_,_,_,_,_,_,_,_,boxOK,_⟩ := h
  have ne : b ≠ a := by
    intro be
    have ee := e i hs
    rw [be] at ee
    omega
  exact ⟨b, (List.mem_cons.mp (boxOK b hb)).resolve_left ne, bx⟩

private theorem retained {a d : Cell} {rest : List Cell} (h : CanDelete a d rest)
    (hd : (active d).Nonempty) {x : E3} (hx : x ∈ (outer d).body (center a d))
    (hr : x ∈ solid rest) : x ∈ (inner d hd).body (center a d) := by
  refine (inner_mem a d hd x).mpr ⟨hx, ?_⟩
  by_cases ha : x ∈ cube a
  · obtain ⟨b,hb,bx⟩ := hr
    obtain ⟨_,_,_,_,_,_,_,_,_,touchOK⟩ := h
    obtain ⟨i,hi,e⟩ := onFace (touchOK b hb (contact ha bx))
    exact ⟨i, hi, e ▸ bx i⟩
  · obtain ⟨i,hi⟩ := not_forall.mp ha
    have hs := ((outer_iff h x).mp hx i).resolve_left hi
    refine ⟨i, ?_, hs⟩
    intro e
    rw [e,add_zero] at hs
    exact hi hs

private theorem inside_sub {a d : Cell} {rest : List Cell} (h : CanDelete a d rest)
    {b : Cell} (hb : b ∈ box a d) : cube b ⊆ (outer d).body (center a d) := by
  intro x hx
  apply (outer_iff h x).mpr
  intro i
  have e := hx i
  rcases (box_iff _ _ _).mp hb i with eq | eq
  · rw [eq] at e
    exact Or.inl e
  · rw [eq] at e
    exact Or.inr e

private def other (a d : Cell) (rest : List Cell) := rest.filter (fun b => b ∉ box a d)

private theorem before {a d : Cell} {rest : List Cell} (h : CanDelete a d rest) :
    solid (a :: rest) = (outer d).body (center a d) ∪ solid (other a d rest) := by
  ext x
  constructor
  · rintro ⟨b,hb,hx⟩
    by_cases bh : b ∈ box a d
    · exact Or.inl (inside_sub h bh hx)
    · have ne : b ≠ a := by
        rintro rfl
        exact bh ((box_iff _ _ _).mpr (fun _ => Or.inl rfl))
      exact Or.inr ⟨b,List.mem_filter.mpr
        ⟨(List.mem_cons.mp hb).resolve_left ne,by simpa using bh⟩,hx⟩
  · rintro (hx | ⟨b,hb,hx⟩)
    · obtain ⟨b,hb,bx,_⟩ := choose_cell h hx
      obtain ⟨_,_,_,_,_,_,_,_,boxOK,_⟩ := h
      exact ⟨b,boxOK b hb,bx⟩
    · exact ⟨b,List.mem_cons_of_mem _ (List.mem_filter.mp hb).1,hx⟩

private theorem after {a d : Cell} {rest : List Cell} (h : CanDelete a d rest)
    (hd : (active d).Nonempty) :
    solid rest = (inner d hd).body (center a d) ∪ solid (other a d rest) := by
  ext x
  constructor
  · intro hx
    have b : x ∈ solid (a :: rest) := by rw [solid_cons]; exact Or.inr hx
    rw [before h] at b
    exact b.imp_left (fun e => retained h hd e hx)
  · rintro (hx | ⟨b,hb,hx⟩)
    · exact inner_sub h hd hx
    · exact ⟨b,(List.mem_filter.mp hb).1,hx⟩

private theorem fixed_overlap {a d : Cell} {rest : List Cell} (h : CanDelete a d rest)
    (hd : (active d).Nonempty) (x : E3) (hx : x ∈ (outer d).body (center a d))
    (hy : x ∈ solid (other a d rest)) :
    (outer d).move (inner d hd) (center a d) (center a d) x = x := by
  obtain ⟨b, hb, bx⟩ := hy
  obtain ⟨hr, hout⟩ := List.mem_filter.mp hb
  have hin := retained h hd hx ⟨b,hr,bx⟩
  apply Radius.fixed
  apply le_antisymm (le_max_left _ _)
  refine le_trans hin ?_
  by_contra! hlt
  have bh : b ∈ box a d := by
    apply (box_iff a d b).mpr
    intro i
    apply strict_line _ _ _ (x i) (direction h i) _ (bx i)
    exact (Finset.le_sup' (fun j => line (coord d j) (x j - center a d j))
      (Finset.mem_univ i)).trans_lt hlt
  simp [bh] at hout

/-- The full geometric content of a certified deletion. -/
theorem deletion {a d : Cell} {rest : List Cell} (h : CanDelete a d rest) :
    Nonempty (↥(solid (a :: rest)) ≃ₜ ↥(solid rest)) := by
  have hd := active_ne h.1
  have compact := solid_compact (a :: rest)
  rw [before h] at compact
  rw [before h, after h hd]
  have sub : (inner d hd).body (center a d) ⊆ (outer d).body (center a d) :=
    fun x hx => ((inner_mem a d hd x).mp hx).1
  have bound (x : E3) : (outer d).val x ≤ 2 * (inner d hd).val x := by
    have he : (outer d).val x ≤ (inner d hd).val x := le_max_left _ _
    by_cases hz : x = 0
    · rw [hz, (outer d).zero, (inner d hd).zero]; simp
    linarith [(inner d hd).pos x hz]
  exact paste compact ((outer d).closed _) (solid_compact _).isClosed sub
    ((outer d).continuous_move (inner d hd) _ _ bound)
    ((outer d).bij (inner d hd) _ _) (fixed_overlap h hd)

theorem reduce_ball {last : Cell} {n : ℕ} {cs : List Cell} (h : Reduces last n cs) :
    Nonempty (↥(solid cs) ≃ₜ ↥(Metric.closedBall (0 : E3) 1)) := by
  induction h with
  | done =>
    have e : solid [last] = cube last := by ext x; simp [solid]
    rw [e]
    exact cube_ball last
  | @step n cubes rest a d split safe _ ih =>
    have e : solid cubes = solid (a :: rest) := by
      ext x
      exact exists_congr fun _ => and_congr_left' split.mem_iff
    rw [e]
    obtain ⟨f⟩ := deletion safe
    obtain ⟨g⟩ := ih
    exact ⟨f.trans g⟩

/-- The exact list in Section 14 consists of 56 distinct cells and its
union of closed Euclidean unit cubes is homeomorphic to the closed 3-ball. -/
theorem paper_ball :
    paper.length = 56 ∧ paper.Nodup ∧
    Nonempty (↥(solid paper) ≃ₜ ↥(Metric.closedBall (0 : E3) 1)) :=
  ⟨ball_reduction.1, ball_reduction.2.1, reduce_ball ball_reduction.2.2⟩

end Chair.BallTopology
