import ChairReal.ShellEstimate
import ChairReal.ShellWindow
import Chair.ShellOccurrence

/-!
# Uniform neighborhood frequencies in translated cubes

Sum over all complete supertiles meeting the window and subtract the
outside portion. The bound is independent of tiling, position and shell.
Window sides are measured in registered grid units.
-/
noncomputable section
namespace Chair.Census.Shells
open Chair.Dissection Chair.Census.Junction Chair.Frequencies

variable {T : Pose → Prop}

theorem window_error (t : Legal T) (s : Shell) (a : Vec) {N n : ℕ}
    (hn : 2 ≤ n) (big : 2 * 2^n ≤ N) :
    |proportion T s (window T a N) - frequency s| ≤
      6 / (8:ℝ)^n + 256000 * (2:ℝ)^n / N := by
  obtain ⟨l,U,rfl,b⟩ := tower t n
  let W := window T a N
  let D := 2 * 2^l.length
  have h : 4 ≤ N := by
    have h₁ : 2^2 ≤ (2:ℕ)^l.length := Nat.pow_le_pow_right (by decide) hn
    omega
  have lo : (N:ℝ)^3 ≤ 64 * (W.card : ℝ) := by exact_mod_cast window_lower t a N h
  have pos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have wn : (0:ℝ) < W.card := by linarith [pow_pos pos 3]
  obtain ⟨P,live,sub⟩ := b.envelope (W := W) fun _ m => ((mem_window t).mp m).1
  have outer : P.biUnion (patch l) ⊆ window T (enlarge a D) (N+2*D) := by
    intro q hq
    obtain ⟨p,hp,m⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨up,r,hr,j⟩ := live p hp
    have mem := List.mem_toFinset.mp m
    have d := b.diameter up mem j
    have rwin := (mem_window t).mp hr
    refine (mem_window t).mpr ⟨b.live up mem,?_⟩
    simp only [enlarge,D]
    omega
  have tail : (P.biUnion (patch l) \ W).card ≤ 1000 * D * N^2 := by
    apply le_trans _ (window_upper t a N D big)
    apply Finset.card_le_card
    exact fun _ m => Finset.mem_sdiff.mpr ⟨outer (Finset.mem_sdiff.mp m).1,
      (Finset.mem_sdiff.mp m).2⟩
  apply (b.estimate hn s (fun p hp => (live p hp).1) sub (by exact_mod_cast wn)).trans
  apply add_le_add_right
  have e : ((P.biUnion (patch l) \ W).card : ℝ) ≤ 1000 * (D:ℝ) * (N:ℝ)^2 := by
    exact_mod_cast tail
  rw [div_le_div_iff₀ wn pos]
  have e' := mul_le_mul_of_nonneg_right e pos.le
  have lo' := mul_le_mul_of_nonneg_left lo (pow_pos (show (0:ℝ) < 2 by norm_num) l.length).le
  unfold D at e'
  push_cast at e'
  linarith only [lo',e']


/-- A single threshold works simultaneously for all seventeen shell types,
all placements of the observation cube and all registered tilings. -/
theorem uniform_frequencies (ε : ℝ) (pos : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : Vec, ∀ T, Legal T → ∀ s : Shell,
      |proportion T s (window T a N) - frequency s| < ε := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (12/ε) (by norm_num : (1:ℝ) < 8)
  let n := max k 2
  have hn : 2 ≤ n := le_max_right _ _
  have pow : 12/ε < (8:ℝ)^n := hk.trans_le
    (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  obtain ⟨M,hM⟩ := exists_nat_gt (512000 * (2:ℝ)^n / ε)
  refine ⟨max M (2*2^n),?_⟩
  intro N hN a T t s
  obtain ⟨le,big⟩ := max_le_iff.mp hN
  apply (window_error t s a hn big).trans_lt
  have h₁ : 6 / (8:ℝ)^n < ε / 2 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 8^n)]
    linarith [(div_lt_iff₀ pos).mp pow]
  have NN : 512000 * (2:ℝ)^n / ε < N := hM.trans_le (by exact_mod_cast le)
  have h₂ : 256000 * (2:ℝ)^n / N < ε / 2 := by
    have nn : (0:ℝ) < N := lt_trans (by positivity) NN
    rw [div_lt_iff₀ nn]
    linarith [(div_lt_iff₀ pos).mp NN]
  linarith

theorem propositionSix :
    (∀ T, Legal T → ∀ p, T p → ∃ s : Shell, Has T p (pattern (some s))) ∧
    (∀ s : Shell, ∃ T, Legal T ∧ ∃ p, T p ∧ shell T p = s) ∧
    (∀ T, Legal T → Exceptional T →
      ExactlyFour T Shell.X ∧ ExactlyFour T Shell.Y) ∧
    (∀ T l U, Tower T l U → ∀ p, U p → 3 ≤ l.length → ∀ s : Shell,
      s ≠ Shell.X → s ≠ Shell.Y → ∃ q ∈ members l p, shell T q = s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : Vec, ∀ T, Legal T → ∀ s : Shell,
      |proportion T s (window T a N) - frequency s| < ε :=
  ⟨fun _ t _ hp => shell_exists t hp,occurs,fun _ t => four_each t,
    fun _ _ _ b _ hp n => b.ordinary hp n,uniform_frequencies⟩

end Chair.Census.Shells
