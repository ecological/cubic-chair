import Chair.ShellDiameter
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform volume and boundary estimates on the registered grid

The window counts tile centers once, with half-open conventions on
opposite faces. Each of the (N−1)³ interior cell samples has an owner
with center in the window, and each chair owns only seven cells.
The enlarged shell is bounded using all 24 proper poses at each site.
-/

noncomputable section
namespace Chair.Census.Shells
open Chair.Dissection Chair.Rotations Chair.Census.Junction Finset

private def pack (v : ℤ × ℤ × ℤ) : Vec := ⟨v.1,v.2.1,v.2.2⟩

private theorem pack_inj : Function.Injective pack := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa [pack] using h

private def cube (a : Vec) (N : ℕ) : Finset Vec :=
  (Ico a.x (a.x+N) ×ˢ Ico a.y (a.y+N) ×ˢ Ico a.z (a.z+N)).image pack

private theorem cube_card (a : Vec) (N : ℕ) : (cube a N).card = N^3 := by
  rw [cube,card_image_of_injective _ pack_inj]
  simp [card_product,Int.card_Ico]
  ring

private theorem cube_mem (a : Vec) (N : ℕ) (v : Vec) :
    v ∈ cube a N ↔ a.x ≤ v.x ∧ v.x < a.x + N ∧ a.y ≤ v.y ∧ v.y < a.y + N ∧
      a.z ≤ v.z ∧ v.z < a.z + N := by
  constructor
  · rintro h
    obtain ⟨⟨x,y,z⟩,m,rfl⟩ := mem_image.mp h
    simpa only [pack,mem_product,mem_Ico,and_assoc] using m
  · intro h
    exact mem_image.mpr ⟨(v.x,v.y,v.z),by simpa only [mem_product,mem_Ico,and_assoc] using h,rfl⟩

private def put (v : Vec × Vec) : Pose := ⟨v.1,v.2⟩

private theorem put_inj : Function.Injective put := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [put] using h

private def candidates (a : Vec) (N : ℕ) :=
  (rotations.toFinset ×ˢ cube a N).image put

private theorem candidate_count (a : Vec) (N : ℕ) : (candidates a N).card = 24 * N^3 := by
  rw [candidates,card_image_of_injective _ put_inj,card_product,cube_card]
  have h : rotations.toFinset.card = 24 := by rw [catalogue_correct.1]; decide +kernel
  rw [h]

private theorem candidate_mem (a : Vec) (N : ℕ) (p : Pose) :
    p ∈ candidates a N ↔ p.h ∈ rotations ∧ p.d ∈ cube a N := by
  constructor
  · intro h
    obtain ⟨⟨f,v⟩,m,rfl⟩ := mem_image.mp h
    simpa only [put,mem_product,List.mem_toFinset] using m
  · rintro ⟨hf,hv⟩
    exact mem_image.mpr ⟨(p.h,p.d),mem_product.mpr ⟨List.mem_toFinset.mpr hf,hv⟩,rfl⟩

open Classical in
def window (T : Pose → Prop) (a : Vec) (N : ℕ) : Finset Pose := (candidates a N).filter T

variable {T : Pose → Prop} {a : Vec} {N : ℕ} {p : Pose}

theorem mem_window (t : Legal T) : p ∈ window T a N ↔
    T p ∧ a.x ≤ p.d.x ∧ p.d.x < a.x + N ∧ a.y ≤ p.d.y ∧ p.d.y < a.y + N ∧
    a.z ≤ p.d.z ∧ p.d.z < a.z + N := by
  classical
  rw [window,mem_filter,candidate_mem,cube_mem]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨t.frame _ h.1,h.2⟩,h.1⟩⟩

def enlarge (a : Vec) (D : ℕ) : Vec := ⟨a.x-D,a.y-D,a.z-D⟩

private def sample (x : Vec) : Vec := add (twice x) ones

private theorem sample_inj : Function.Injective sample := by
  rintro ⟨x,y,z⟩ ⟨i,j,k⟩ h
  simp only [sample,add,twice,ones,Vec.mk.injEq] at h ⊢
  omega

private theorem offset_bounds : ∀ f ∈ rotations, ∀ v ∈ V,
    (act f v).x.natAbs ≤ 1 ∧ (act f v).y.natAbs ≤ 1 ∧ (act f v).z.natAbs ≤ 1 := by
  rw [catalogue_correct.1]
  decide +kernel

private theorem sample_owner (t : Legal T) (a : Vec) (N : ℕ) :
    (cube a (N-1)).image sample ⊆ (window T a N).biUnion (fun p => (cells p).toFinset) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,own⟩ := t.cover (sample v) (by simp only [sample,Site,add,twice,ones]; omega)
  refine mem_biUnion.mpr ⟨q,(mem_window t).mpr ⟨hq,?_⟩,List.mem_toFinset.mpr own⟩
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp own
  have b := offset_bounds _ (t.frame _ hq) _ hu
  rw [cube_mem] at hv
  simp only [sample,cell,ones,twice,add,Vec.mk.injEq] at eq
  omega

theorem window_lower (t : Legal T) (a : Vec) (N : ℕ) (h : 4 ≤ N) :
    N^3 ≤ 64 * (window T a N).card := by
  have h₁ := (card_le_card (sample_owner t a N)).trans card_biUnion_le
  rw [card_image_of_injective _ sample_inj,cube_card] at h₁
  have h₂ : (N-1)^3 ≤ (window T a N).card * 7 := by
    apply h₁.trans
    have e (p : Pose) : (cells p).toFinset.card ≤ 7 := List.toFinset_card_le (cells p)
    exact (sum_le_sum (fun p _ => e p)).trans (by simp)
  have h₃ := Nat.pow_le_pow_left (show N ≤ 2 * (N-1) by omega) 3
  rw [Nat.mul_pow] at h₃
  omega

theorem window_upper (t : Legal T) (a : Vec) (N D : ℕ) (h : D ≤ N) :
    ((window T (enlarge a D) (N+2*D)) \ (window T a N)).card ≤ 1000 * D * N^2 := by
  classical
  have sub : candidates a N ⊆ candidates (enlarge a D) (N+2*D) := by
    intro p hp
    rw [candidate_mem,cube_mem] at hp ⊢
    refine ⟨hp.1,?_⟩
    simp only [enlarge]
    omega
  have upper : window T (enlarge a D) (N+2*D) \ window T a N ⊆
      candidates (enlarge a D) (N+2*D) \ candidates a N := by
    intro p hp
    obtain ⟨m,e⟩ := mem_sdiff.mp hp
    have live := ((mem_window t).mp m).1
    exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,fun y => e (mem_filter.mpr ⟨y,live⟩)⟩
  apply (card_le_card upper).trans
  rw [card_sdiff_of_subset sub,candidate_count,candidate_count,Nat.sub_le_iff_le_add]
  have b := Nat.mul_le_mul_left (D*N) h
  have c := Nat.mul_le_mul_left (D*D) h
  nlinarith [Nat.zero_le (D*N^2)]

end Chair.Census.Shells
