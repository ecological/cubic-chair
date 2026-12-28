import ChairReal.NetworkVolume
import Chair.Frame

/-! # Rotation invariance of the actual occupied node

Use doubled unit centers about the node origin. It suffices to check the
mask under a cyclic permutation and a quarter turn. A small list of words
certifies that these generate all 24 proper frames.
-/

namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Census

variable {q : ℕ}

def dbl (x : Vec) : Vec := add (twice x) ones

theorem dbl_inj : Function.Injective dbl := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  simp [dbl,twice,add] at h
  simp
  omega

theorem act_scale (r : Vec) (n : ℤ) (x : Vec) :
    act r (scale n x) = scale n (act r x) := by
  have h (i : ℤ) : coord i (scale n x) = n * coord i x := by simp [coord,scale]
  exact (Vec.mk.injEq ..).mpr ⟨h _,h _,h _⟩

theorem act_sub (r x y : Vec) : act r (sub x y) = sub (act r x) (act r y) := by
  have eq (a b : Vec) : sub a b = add a (scale (-1) b) := by simp [add,scale,sub,sub_eq_add_neg]
  rw [eq,act_add,act_scale,← eq]

theorem inside_unpack [NeZero q] (x : Triple q) : Inside q (unpack x) := by
  simp only [Inside,unpack]
  have := ZMod.val_lt x.1
  have := ZMod.val_lt x.2.1
  have := ZMod.val_lt x.2.2
  omega

def raw (q : ℕ) (k b u : Vec) := dbl (lowerCorner q zero k b u)

/-- The node represented by the doubled centers of its unit cubes. -/
def Node (q : ℕ) (x : Vec) : Prop :=
  ∃ k b u, Inside q k ∧ b ∈ blocks ∧ Inside q u ∧
    Occupied q (sub k (scale (radius q) ones)) b u ∧ x = raw q k b u

theorem node_iff [NeZero q] {x : Vec} : Node q x ↔
    ∃ i ∈ packed q, x = raw q (unpack i.1) i.2.1 (unpack i.2.2) := by
  constructor
  · rintro ⟨k,b,u,hk,hb,hu,ho,rfl⟩
    obtain ⟨j,rfl⟩ := unpack_surjective _ hk
    obtain ⟨a,rfl⟩ := unpack_surjective _ hu
    exact ⟨(j,⟨b,List.mem_toFinset.mpr hb⟩,a),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ho⟩,rfl⟩
  · rintro ⟨⟨k,b,u⟩,hi,rfl⟩
    exact ⟨_,_,_,inside_unpack k,List.mem_toFinset.mp b.property,inside_unpack u,
      (Finset.mem_filter.mp hi).2,rfl⟩

private def frame (a : Bool) : Vec := if a then ⟨-2,1,3⟩ else ⟨2,3,1⟩
private def spin (a : Bool) (q : ℕ) (v : Vec) : Vec :=
  if a then ⟨q-1-v.y,v.x,v.z⟩ else ⟨v.y,v.z,v.x⟩

private theorem spin_inside {v : Vec} (h : Inside q v) (a : Bool) : Inside q (spin a q v) := by
  cases a <;> simp [spin,Inside] at * <;> omega

set_option maxHeartbeats 6000000 in
private theorem spin_table : ∀ b ∈ blocks, -1 ≤ mode b ∧ mode b ≤ 3 ∧
    ∀ a : Bool, weight (spin a 6 b) = act (frame a) (weight b) ∧
      mode (spin a 6 b) = rotatedMode (frame a) (mode b) := by decide +kernel

private theorem spin_target {b : Vec} (hb : b ∈ blocks) (u : Vec) (a : Bool) :
    target q (spin a 6 b) (spin a q u) = target q b u := by
  obtain ⟨lo,hi,t⟩ := spin_table b hb
  rw [target,(t a).2,target]
  have cases : mode b = -1 ∨ mode b = 0 ∨ mode b = 1 ∨ mode b = 2 ∨ mode b = 3 := by omega
  rcases cases with h|h|h|h|h <;> cases a <;>
    simp [h,rotatedMode,frame,spin,coord] ; split_ifs <;> omega

private theorem spin_mask (odd : (q : ℤ) = 2*radius q+1) {k b u : Vec} (hb : b ∈ blocks)
    (h : Occupied q (sub k (scale (radius q) ones)) b u) (a : Bool) :
    Occupied q (sub (spin a q k) (scale (radius q) ones)) (spin a 6 b) (spin a q u) := by
  have e : sub (spin a q k) (scale (radius q) ones) =
      act (frame a) (sub k (scale (radius q) ones)) := by
    cases a <;> simp [frame,spin,act,sub,scale,ones,coord] ; omega
  have dot_eq (v w : Vec) : dot (act (frame a) v) (act (frame a) w) = dot v w := by
    cases a <;> simp [frame,act,dot,coord] <;> ring
  rw [Occupied,spin_target hb,(spin_table _ hb).2.2 a |>.1,e,dot_eq]
  exact h

theorem inside_blocks {b : Vec} (hb : Inside 6 b) : b ∈ blocks := by
  have one (x : ℤ) (h : 0 ≤ x ∧ x < (6:ℕ)) : x ∈ (#[0,1,2,3,4,5] : Array ℤ).toList := by
    simp
    omega
  exact List.mem_flatMap.mpr ⟨b.x,one _ hb.1,List.mem_flatMap.mpr
    ⟨b.y,one _ hb.2.1,List.mem_map.mpr ⟨b.z,one _ hb.2.2,rfl⟩⟩⟩

private theorem spin_node (odd : (q : ℤ) = 2*radius q+1) {x : Vec} (h : Node q x) (a : Bool) :
    Node q (act (frame a) x) := by
  obtain ⟨k,b,u,hk,hb,hu,ho,rfl⟩ := h
  refine ⟨_,_,_,spin_inside hk a,inside_blocks (spin_inside
    (block_digits (List.mem_toFinset.mpr hb)) a),spin_inside hu a,spin_mask odd hb ho a,?_⟩
  cases a <;> simp [raw,dbl,twice,add,lowerCorner,zero,low_eq odd,halfPitch,act,frame,coord,spin,ones]
  ring

private def word : List Bool → Vec
  | [] => identity
  | a::l => act (frame a) (word l)

private def words : List (List Bool) := [
  [],[false],[true],[false,false],[true,false],[false,true],[true,true],
  [true,false,false],[false,true,false],[true,true,false],[false,false,true],
  [true,false,true],[false,true,true],[true,true,true],[false,true,false,false],
  [true,true,false,false],[false,false,true,false],[true,false,true,false],
  [false,true,false,true],[true,true,false,true],[false,false,true,true],
  [true,false,true,true],[false,true,false,true,false],[true,true,false,true,false]]

theorem node_rotate (odd : (q : ℤ) = 2*radius q+1) {r x : Vec}
    (hr : r ∈ rotations) (h : Node q x) : Node q (act r x) := by
  have gen : ∀ s ∈ rotations, ∃ l ∈ words, word l = s := by
    rw [catalogue_correct.1]
    decide +kernel
  obtain ⟨l,hl,rfl⟩ := gen _ hr
  clear hr hl
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [word,act_compose]
    exact spin_node odd ih a

end Chair.Network
