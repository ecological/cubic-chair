import Chair.SeedDefs
import Chair.Inflation

/-!
# Nested seed levels and coverage (§6)

The eight seed chairs reappear in the first inflated patch. Their nested
iterates cover every site of the doubled grid. At level i the patch
already covers the cube of radius 2^i in ordinary grid units.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem seed_facts : (∀ p ∈ seed, p.h ∈ rotations) ∧
    (∀ p ∈ seed, ∀ q ∈ seed, p ≠ q →
      disjoint p q = true ∧ (adjacent p q = true → relative p q ∈ ordinary)) := by
  rw [catalogue_correct.1]
  decide +kernel

private theorem seed_cover : ∀ x ∈ corners, ∃ p ∈ seed, x ∈ cells p := by
  decide +kernel

private theorem seed_persists : ∀ p ∈ seed, p ∈ level 1 := by
  decide +kernel

private theorem level_step (i : Nat) : level i ⊆ level (i+1) := by
  induction i with
  | zero => exact fun _ hp => seed_persists _ hp
  | succ i ih =>
    intro p hp
    rw [level] at hp ⊢
    obtain ⟨q,hq,e⟩ := List.mem_flatMap.mp hp
    exact List.mem_flatMap.mpr ⟨q,ih hq,e⟩

theorem level_mono {i j : Nat} (h : i ≤ j) : level i ⊆ level j := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact ih.trans (level_step _)

theorem level_frame (i : Nat) (p : Pose) (hp : p ∈ level i) : p.h ∈ rotations := by
  induction i generalizing p with
  | zero => exact seed_facts.1 p hp
  | succ i ih =>
    rw [level] at hp
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hf := (mem_rotations_iff _).mpr (proper_frames k hk).2
    exact rotation_product _ (ih q hq) _ hf

private theorem corner_of_signs {a b c : Int}
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) (hc : c = -1 ∨ c = 1) :
    (⟨a,b,c⟩ : Vec) ∈ corners := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> decide

/-- Every odd coordinate lies in a parent interval of length four
in doubled coordinates. The parent coordinate is also odd. -/
private theorem halve_site {x : Int} {r : Nat} (ho : x % 2 = 1)
    (hx : x.natAbs < 2*(r*2)) :
    ∃ y s : Int, y % 2 = 1 ∧ y.natAbs < 2*r ∧ (s = -1 ∨ s = 1) ∧ x = y+y+s := by
  refine ⟨2*(x/4)+1, x - 2*(2*(x/4)+1), ?_⟩
  omega

/-- In doubled coordinates, the sites of the cube at level i have
coordinates of absolute value strictly below 2 · 2^i. -/
theorem level_cover (i : Nat) (x : Vec) (hs : Site x)
    (hx : x.x.natAbs < 2 * 2^i) (hy : x.y.natAbs < 2 * 2^i)
    (hz : x.z.natAbs < 2 * 2^i) : ∃ p ∈ level i, x ∈ cells p := by
  induction i generalizing x with
  | zero =>
    apply seed_cover
    unfold Site at hs
    simp only [Nat.pow_zero, Nat.mul_one] at hx hy hz
    exact corner_of_signs (by omega) (by omega) (by omega)
  | succ i ih =>
    rw [Nat.pow_succ] at hx hy hz
    obtain ⟨a,u,ha,ba,hu,ea⟩ := halve_site hs.1 hx
    obtain ⟨b,v,hb,bb,hv,eb⟩ := halve_site hs.2.1 hy
    obtain ⟨c,w,hc,bc,hw,ec⟩ := halve_site hs.2.2 hz
    obtain ⟨p,hp,hm⟩ := ih ⟨a,b,c⟩ ⟨ha,hb,hc⟩ ba bb bc
    obtain ⟨k,hk,he⟩ := inflate_covers (level_frame i p hp) hm (corner_of_signs hu hv hw)
    rw [level]
    refine ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨k,hk,rfl⟩⟩,?_⟩
    change (⟨x.x,x.y,x.z⟩ : Vec) ∈ _
    rw [ea,eb,ec]
    exact he

theorem limit_cover : ∀ x, Site x → ∃ p, limitTiling p ∧ x ∈ cells p := by
  intro x hs
  let i := x.x.natAbs + x.y.natAbs + x.z.natAbs
  have bound : i < 2^i := Nat.lt_two_pow_self
  have hx : x.x.natAbs ≤ i := by unfold i; omega
  have hy : x.y.natAbs ≤ i := by unfold i; omega
  have hz : x.z.natAbs ≤ i := by unfold i; omega
  obtain ⟨p,hp,hm⟩ := level_cover i x hs (by omega) (by omega) (by omega)
  exact ⟨p,⟨i,hp⟩,hm⟩

end Chair.Census
