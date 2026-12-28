import Chair.ShellDiameter
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Uniform error estimates for finite patches of a legal tiling -/
noncomputable section
namespace Chair.Census.Shells
open Chair.Dissection Chair.Census.Junction Chair.Frequencies

variable {T U : Pose → Prop} {l : List Vec} {p : Pose}

def frequency (s : Shell) : ℝ := (weight s : ℝ) / 64

def score (T : Pose → Prop) (s : Shell) (p : Pose) : ℝ :=
  (if shell T p = s then 1 else 0) - frequency s

private theorem total (T : Pose → Prop) (s : Shell) (W : Finset Pose) :
    ∑ p ∈ W, score T s p =
    ((W.filter (fun p => shell T p = s)).card : ℝ) - W.card * frequency s := by
  simp only [score,Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul]

private theorem remainder_bound (T : Pose → Prop) (s : Shell) (W : Finset Pose) :
    |∑ p ∈ W, score T s p| ≤ W.card := by
  calc
    _ ≤ ∑ p ∈ W, |score T s p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ W, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      unfold score
      have h : 0 ≤ frequency s ∧ frequency s ≤ 1 := by
        cases s <;> norm_num [frequency,weight]
      rw [abs_le]
      split <;> constructor <;> linarith
    _ = _ := by simp

private theorem list_count {ps : List Pose} (d : ps.Nodup) (s : Shell) :
    ((ps.toFinset.filter (fun p => shell T p = s)).card : ℤ) = count T ps s := by
  let f := fun p => shell T p == s
  have eq : (ps.filter f).toFinset = ps.toFinset.filter (fun p => shell T p = s) := by
    ext p
    simp [f]
  rw [← eq,List.toFinset_card_of_nodup (d.filter f),count,List.count_eq_countP,
    List.countP_eq_length_filter,List.filter_map,List.length_map]
  rfl

theorem Tower.score_bound (b : Tower T l U) (hp : U p) (hn : 2 ≤ l.length) (s : Shell) :
    |∑ q ∈ (members l p).toFinset, score T s q| ≤ 6 := by
  rw [total,List.toFinset_card_of_nodup (b.nodup hp),b.length hp]
  have h := b.error hp hn s
  rw [← list_count (b.nodup hp)] at h
  have pow : (8 : ℝ)^l.length = 8^(l.length-2)*64 := by
    conv => lhs; rw [← Nat.sub_add_cancel hn,pow_add]
    norm_num
  push_cast
  rw [pow,frequency,abs_le]
  have c : (↑(((members l p).toFinset.filter (fun q => shell T q = s)).card) : ℝ) -
      weight s * 8^(l.length-2) ∈ Set.Icc (-6 : ℝ) 6 := by
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  constructor <;> linarith [c.1,c.2]

def patch (l : List Vec) (p : Pose) := (members l p).toFinset

theorem Tower.envelope (b : Tower T l U) {W : Finset Pose} (live : ∀ p ∈ W, T p) :
    ∃ P : Finset Pose, (∀ p ∈ P, U p ∧ ∃ r ∈ W, r ∈ members l p) ∧
      W ⊆ P.biUnion (patch l) := by
  classical
  have pick : ∀ r, ∃ p, r ∈ W → U p ∧ r ∈ members l p := by
    intro r
    by_cases h : r ∈ W
    · obtain ⟨p,hp,m⟩ := b.covers (live _ h)
      exact ⟨p,fun _ => ⟨hp,m⟩⟩
    · exact ⟨r,fun m => (h m).elim⟩
  choose f hf using pick
  refine ⟨W.image f,?_,?_⟩
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hf r hr).1,r,hr,(hf r hr).2⟩
  · intro r hr
    exact Finset.mem_biUnion.mpr ⟨f r,Finset.mem_image_of_mem _ hr,
      List.mem_toFinset.mpr (hf r hr).2⟩


def proportion (T : Pose → Prop) (s : Shell) (W : Finset Pose) : ℝ :=
  ((W.filter (fun p => shell T p = s)).card : ℝ) / W.card

private theorem ratio {x y n u : ℝ} (hn : 0 < n) (_hu : 0 < u)
    (le : |x| ≤ 6*n/u + y) : |x/n| ≤ 6/u + y/n := by
  rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
  rw [add_mul,div_mul_cancel₀ _ hn.ne',div_mul_eq_mul_div]
  exact le

/-- Include entire level-n supertiles meeting W. Charge their parts
outside the window to the finite difference with W. -/
theorem Tower.estimate (b : Tower T l U) (hn : 2 ≤ l.length) (s : Shell)
    {P W : Finset Pose} (live : ∀ p ∈ P, U p)
    (sub : W ⊆ P.biUnion (patch l)) (hw : 0 < W.card) :
    |proportion T s W - frequency s| ≤ 6 / (8:ℝ)^l.length +
      2 * ((P.biUnion (patch l) \ W).card : ℝ) / W.card := by
  have dis : (P : Set Pose).PairwiseDisjoint (patch l) := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro r x y
    exact ne (b.unique (live p hp) (live q hq) (List.mem_toFinset.mp x) (List.mem_toFinset.mp y))
  let B := P.biUnion (patch l)
  have hB : B.card = P.card * 8^l.length := by
    rw [show B = P.biUnion (patch l) from rfl, Finset.card_biUnion dis]
    have each (p) (hp : p ∈ P) : (patch l p).card = 8^l.length :=
      (List.toFinset_card_of_nodup (b.nodup (live p hp))).trans (b.length (live p hp))
    rw [Finset.sum_congr rfl each,Finset.sum_const,smul_eq_mul]
  have whole : |∑ q ∈ B, score T s q| ≤ P.card * (6:ℝ) := by
    rw [show B = P.biUnion (patch l) from rfl,Finset.sum_biUnion dis]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _p ∈ P, (6:ℝ) := Finset.sum_le_sum (fun p hp => b.score_bound (live p hp) hn s)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

  have card : ((B \ W).card : ℝ) + W.card = (P.card : ℝ) * 8^l.length := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card sub).trans hB
  have sum := Finset.sum_sdiff (f := score T s) sub
  have wn : (0:ℝ) < W.card := by exact_mod_cast hw
  have pow : (6:ℝ) ≤ 8^l.length := by
    exact le_trans (by norm_num : (6:ℝ) ≤ 8^2) (pow_le_pow_right₀ (by norm_num) hn)
  have div : proportion T s W - frequency s = (∑ q ∈ W, score T s q) / W.card := by
    rw [total, proportion]
    field_simp
  rw [div]
  apply ratio wn (by linarith)
  have partSum : |∑ q ∈ W, score T s q| ≤ P.card * (6:ℝ) + (B \ W).card := by
    have k := remainder_bound T s (B \ W)
    rw [abs_le] at whole k ⊢
    change (∑ q ∈ B \ W, score T s q) + _ = ∑ q ∈ B, score T s q at sum
    constructor <;> linarith
  apply partSum.trans
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith : (0:ℝ) < 8^l.length)]
  have h := mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg (α := ℝ) (B \ W).card)
  change ((P.card : ℝ)*6 + (B \ W).card - 2 * (B \ W).card) * 8^l.length ≤ 6 * W.card
  linarith only [h,card]

end Chair.Census.Shells
