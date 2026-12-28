import ChairReal.BallRealization
import ChairReal.BallVertexData

/-!
# Intrinsic rigidity of the edited 56-cube solid

An isometry of the solid onto itself preserves points which are not
midpoints of any nontrivial chord. Every such point is a vertex of
a constituent cube. Four of them form an ordered tetrahedron with
a unique distance signature even among all the candidate vertices.
No grid alignment or choice of handedness is assumed.
-/

noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Set Landmarks

private def pt (a : Cell) : E3 := euclid fun i => (coord a i : ℝ)

private def sharp (x : E3) : Prop :=
  x ∈ solid paper ∧ ∀ y ∈ solid paper, ∀ z ∈ solid paper,
    (∀ i, y i + z i = 2 * x i) → y = x

private theorem is_corner {a p : Cell} (h : corners a p) (i : Fin 3) :
    coord p i = coord a i ∨ coord p i = coord a i + 1 := by
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem sharp_of_exposed {p : Cell} (h : exposed p) : sharp (pt p) := by
  constructor
  · obtain ⟨a, ha, e⟩ := h.1
    refine ⟨a,ha, fun i => ?_⟩
    change segment (coord a i) (coord p i : ℝ)
    rcases is_corner e i with he | he <;> rw [he] <;> simp [segment]
  · rintro y ⟨a,ha,hy⟩ z ⟨b,hb,hz⟩ hm
    have per (i : Fin 3) : bracket (coord a i) (coord b i) (coord p i) := by
      have j := hy i
      have k := hz i
      unfold segment at j k
      have v : y i + z i = 2 * (coord p i : ℝ) := hm i
      refine ⟨(Int.cast_le (R := ℝ)).mp ?_, (Int.cast_le (R := ℝ)).mp ?_⟩ <;>
        push_cast <;> linarith
    obtain ⟨rfl, e⟩ := h.2 a ha b hb ⟨per 0, per 1, per 2⟩
    apply PiLp.ext
    intro i
    have j := hy i
    have k := hz i
    unfold segment at j k
    have v : y i + z i = 2 * (coord p i : ℝ) := hm i
    change y i = (coord p i : ℝ)
    rcases is_corner e i with he | he <;> rw [he] at v ⊢ <;> push_cast at v ⊢ <;> linarith

private theorem mid_image (e : E3 ≃ᵢ E3) (x y z : E3)
    (h : ∀ i, y i + z i = 2 * x i) (i : Fin 3) :
    e y i + e z i = 2 * e x i := by
  have hy := linearMatrix_sub e (euclid.symm y) (euclid.symm x) i
  have hz := linearMatrix_sub e (euclid.symm z) (euclid.symm x) i
  have step (j : Fin 3) : euclid.symm y j - euclid.symm x j =
      -(euclid.symm z j - euclid.symm x j) := by
    change y j - x j = -(z j - x j)
    linarith [h j]
  have reduce (w : E3) : inCoords e (euclid.symm w) i = e w i := by
    rw [inCoords, euclid.apply_symm_apply]
    rfl
  simp only [reduce, step, mul_neg, Finset.sum_neg_distrib] at hy hz
  linarith

private theorem sharp_image {e : E3 ≃ᵢ E3} (h : e '' solid paper = solid paper)
    {x : E3} (hx : sharp x) : sharp (e x) := by
  have rev {u : E3} (hu : u ∈ solid paper) : e.symm u ∈ solid paper := by
    rw [← h] at hu
    obtain ⟨v,hv,rfl⟩ := hu
    rwa [e.symm_apply_apply]
  refine ⟨h ▸ (show e x ∈ e '' solid paper from ⟨x,hx.1,rfl⟩), ?_⟩
  intro y hy z hz eq
  have he := mid_image e.symm (e x) y z eq
  rw [e.symm_apply_apply] at he
  exact e.symm.injective ((hx.2 _ (rev hy) _ (rev hz) he).trans (e.symm_apply_apply x).symm)

private theorem endpoints {a : ℤ} {x : ℝ} (h : segment a x) :
    let y := min ((a : ℝ) + 1) (2*x-a)
    segment a y ∧ segment a (2*x-y) ∧
    (y = x → x = (a : ℝ) ∨ x = (a : ℝ) + 1) := by
  unfold segment at h ⊢
  dsimp only
  rcases le_total ((a : ℝ)+1) (2*x-a) with hh | hh
  · rw [min_eq_left hh]
    refine ⟨⟨by linarith,le_rfl⟩,⟨by linarith,by linarith⟩,fun e => Or.inr e.symm⟩
  · rw [min_eq_right hh]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,fun _ => Or.inl (by linarith)⟩

private theorem sharp_vertex {x : E3} (h : sharp x) : ∃ v ∈ vertices, x = pt v := by
  obtain ⟨a,ha,hx⟩ := h.1
  let y := euclid fun i => min ((coord a i : ℝ)+1) (2*x i - (coord a i : ℝ))
  let z := euclid fun i => 2*x i - y i
  have j : y ∈ cube a := fun i => (endpoints (hx i)).1
  have k : z ∈ cube a := fun i => (endpoints (hx i)).2.1
  have e := h.2 y ⟨a,ha,j⟩ z ⟨a,ha,k⟩ (fun i => by
    change y i + (2*x i - y i) = _
    ring)
  have v (i : Fin 3) : ∃ n ∈ [coord a i, coord a i + 1], x i = (n : ℝ) := by
    rcases (endpoints (hx i)).2.2 (congrArg (fun u : E3 => u i) e) with h1 | h2
    · exact ⟨_, List.mem_cons_self, h1⟩
    · exact ⟨coord a i+1, by simp, by rw [Int.cast_add, Int.cast_one]; exact h2⟩
  obtain ⟨i,hi,h0⟩ := v 0
  obtain ⟨j,hj,h1⟩ := v 1
  obtain ⟨k,hk,h2⟩ := v 2
  refine ⟨_,all_vertices _ ha _ hi _ hj _ hk,PiLp.ext ?_⟩
  intro n
  rcases (show ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 by decide) n with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2


private theorem square (x y : E3) : dist x y ^ 2 =
    (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

private theorem dist_vertices (a b : Cell) : dist (pt a) (pt b) ^ 2 = (d2 a b : ℝ) := by
  rw [square]
  simp only [pow_two, d2, Int.cast_add, Int.cast_mul, Int.cast_sub]
  rfl

private theorem signature {e : E3 ≃ᵢ E3} {p q a b : Cell}
    (hp : e (pt p) = pt a) (hq : e (pt q) = pt b) : d2 a b = d2 p q := by
  apply (Int.cast_injective (α := ℝ))
  rw [← dist_vertices, ← dist_vertices, ← hp, ← hq, e.dist_eq]

private theorem fixed_vertices (e : E3 ≃ᵢ E3) (h : e '' solid paper = solid paper) :
    e (pt A) = pt A ∧ e (pt B) = pt B ∧ e (pt C) = pt C ∧ e (pt O) = pt O := by
  have im {p : Cell} (hp : exposed p) := sharp_vertex (sharp_image h (sharp_of_exposed hp))
  obtain ⟨a,ha,ea⟩ := im four_exposed.1
  obtain ⟨b,hb,eb⟩ := im four_exposed.2.1
  obtain ⟨c,hc,ec⟩ := im four_exposed.2.2.1
  obtain ⟨d,hd,ed⟩ := im four_exposed.2.2.2
  obtain ⟨rfl,rfl,rfl,rfl⟩ := rigid a ha b hb ((signature ea eb).trans (by decide)) c hc
    ((signature ea ec).trans (by decide)) ((signature eb ec).trans (by decide)) d hd
    ((signature ea ed).trans (by decide)) ((signature eb ed).trans (by decide))
    ((signature ec ed).trans (by decide))
  exact ⟨ea,eb,ec,ed⟩

/-- Every ambient Euclidean symmetry of the model is the identity. -/
theorem paper_rigid (e : E3 ≃ᵢ E3) (h : e '' solid paper = solid paper) :
    e = IsometryEquiv.refl E3 := by
  obtain ⟨a,b,c,o⟩ := fixed_vertices e h
  apply IsometryEquiv.ext
  intro x
  have eq {p : Cell} (he : e (pt p) = pt p) : dist (e x) (pt p)^2 = dist x (pt p)^2 := by
    exact congrArg (fun u : ℝ => u ^ 2) ((congrArg (dist (e x)) he.symm).trans (e.dist_eq x _))
  have ha := eq a
  have hb := eq b
  have hc := eq c
  have ho := eq o
  simp only [square, show ∀ p i, (pt p) i = (coord p i : ℝ) from fun _ _ => rfl]
    at ha hb hc ho
  norm_num [show ∀ p, coord p 0 = p.x from fun _ => rfl,
    show ∀ p, coord p 1 = p.y from fun _ => rfl,
    show ∀ p, coord p 2 = p.z from fun _ => rfl, A, B, C, O] at ha hb hc ho
  ring_nf at ha hb hc ho
  change e x = x
  apply PiLp.ext
  intro i
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;>
    linarith only [ha, hb, hc, ho]

end Chair.BallTopology
