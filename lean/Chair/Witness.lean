import Chair.Neighbor
import Chair.Pivot

/-!
# Certifying individual neighbors and shells (§4)

A list of proposed neighbors can be checked directly, without rerunning the
search or first reducing the full candidate pool. Each entry must belong
to the correct class of frames, touch the root without overlap, and match
its labels. Each pair must be disjoint everywhere and match in both directions.
Finally, every exterior cell of the root must have an owner. This test
certifies local admissibility only. It does not assert either extendability
to a global tiling or completeness of a supplied list of witnesses.

Bit masks accelerate the pair tests. At each face center one mask contains
the bit for the actual label, and the other contains every forbidden label
for an opposite face. A shared bit means conflict. Only soundness requires
proof. If distinct centers collided in the address calculation, they could
only cause the check to reject a witness.
-/

namespace Chair.Census
open Chair.Dissection Chair.Contacts Chair.Panels Chair.Rotations

private def unionBits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a ||| unionBits f l

private theorem bit_mem {α : Type} {f : α → Nat} {l : List α}
    {x : α} {i : Nat} (h : x ∈ l) (hb : (f x).testBit i = true) :
    (unionBits f l).testBit i = true := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inl hb
    · exact Or.inr (ih h')

private theorem no_bit {a b i : Nat} (h : a &&& b = 0)
    (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have := congrArg (fun n : Nat => n.testBit i) h
  simp [Nat.testBit_and, ha, hb] at this

private def address (x : Vec) : Nat :=
  let k := if x.x % 2 = 0 then 0 else if x.y % 2 = 0 then 1 else 2
  (x.x + 6).toNat / 2 + 7 * ((x.y + 6).toNat / 2) +
    49 * ((x.z + 6).toNat / 2) + 343 * k

private def occupancy (p : Pose) : Nat :=
  unionBits (fun v => 2 ^ address v) (cells p)

private theorem occupied {p : Pose} {x : Vec} (h : x ∈ cells p) :
    (occupancy p).testBit (address x) = true := by
  unfold occupancy
  apply bit_mem h
  simp

private theorem separate {p q : Pose} (h : occupancy p &&& occupancy q = 0) :
    disjoint p q = true := by
  simp [disjoint]
  exact fun _ hx hy => no_bit h (occupied hx) (occupied hy)

/-- One of two depth labels, with three ternary coordinates for the full rule. -/
private def encode (d : Nat) (v : Vec) : Nat :=
  27 * (d - 1) + (v.x + 1).toNat + 3 * (v.y + 1).toNat + 9 * (v.z + 1).toNat

private def colorCode (full : Bool) (p : Pose) (i : Nat) : Nat :=
  if full then encode (depth i) (act p.h (beta i)) else depth i

private def oppositeCode (full : Bool) (p : Pose) (i : Nat) : Nat :=
  if full then encode (depth i) (sub zero (act p.h (beta i))) else depth i

private def bounded (v : Vec) : Prop :=
  -1 ≤ v.x ∧ v.x ≤ 1 ∧ -1 ≤ v.y ∧ v.y ≤ 1 ∧ -1 ≤ v.z ∧ v.z ≤ 1

private theorem in_range {i : Nat} (hi : i ∈ indices) (r : Vec) :
    1 ≤ depth i ∧ depth i ≤ 2 ∧ bounded (act r (beta i)) := by
  have tab : ∀ j ∈ indices, 1 ≤ depth j ∧ depth j ≤ 2 ∧ bounded (beta j) := by
    unfold bounded
    decide +kernel
  obtain ⟨hd,hu,hb⟩ := tab i hi
  have one (k : Int) : -1 ≤ coord k (beta i) ∧ coord k (beta i) ≤ 1 := by
    unfold bounded at hb
    unfold coord
    repeat' first | split | omega
  exact ⟨hd,hu,(one r.x).1,(one r.x).2,(one r.y).1,(one r.y).2,one r.z⟩

private theorem code_lt {i : Nat} (hi : i ∈ indices) (full : Bool) (p : Pose) :
    colorCode full p i < 54 := by
  have h := in_range hi p.h
  unfold bounded at h
  cases full <;> simp only [colorCode, encode, if_true, Bool.false_eq_true, if_false] <;> omega

private theorem equal_code {i j : Nat} (hi : i ∈ indices) (hj : j ∈ indices)
    {p q : Pose} (he : colorCode true p i = oppositeCode true q j) :
    depth i = depth j ∧ add (act p.h (beta i)) (act q.h (beta j)) = zero := by
  have a := in_range hi p.h
  have b := in_range hj q.h
  simp only [bounded, colorCode, oppositeCode, encode, sub, add, zero, if_true,
    Vec.mk.injEq] at a b he ⊢
  omega

private def actual (full : Bool) (p : Pose) : Nat :=
  unionBits (fun f => 2 ^ (54 * address f.center + colorCode full p f.num)) (place p)

private def forbidden (full : Bool) (p : Pose) : Nat :=
  unionBits (fun f => ((2^54 - 1) ^^^ 2 ^ oppositeCode full p f.num) <<< (54 * address f.center))
    (place p)

private theorem no_conflict {full : Bool} {p q : Pose}
    (h : actual full p &&& forbidden full q = 0) {i j : Nat}
    (hm : (i,j) ∈ across p q) :
    colorCode full p i = oppositeCode full q j := by
  have hi := (across_indices hm).1
  obtain ⟨a,ha,hba⟩ := List.mem_flatMap.mp hm
  obtain ⟨b,hb,he⟩ := List.mem_filterMap.mp hba
  split at he
  · rename_i hg
    cases he
    have hlt : colorCode full p a.num < 54 := code_lt hi full p
    apply Classical.byContradiction
    intro hn
    apply no_bit (i := 54 * address a.center + colorCode full p a.num) h
    · unfold actual
      apply bit_mem ha
      simp
    · unfold forbidden
      apply bit_mem hb
      simp only [← hg.1]
      simp [Nat.testBit_shiftLeft, Nat.testBit_xor, Ne.symm hn]
      exact (Nat.testBit_two_pow_sub_one 54 _).trans (decide_eq_true hlt)
  · contradiction

private theorem full_rule {p q : Pose} (h : actual true p &&& forbidden true q = 0) :
    fullBetween p q = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ hm
  obtain ⟨hi,hj⟩ := across_indices hm
  obtain ⟨hd,hv⟩ := equal_code hi hj (no_conflict h hm)
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hd, beq_iff_eq.mpr hv⟩

private theorem binary_rule {p q : Pose} (h : actual false p &&& forbidden false q = 0) :
    binaryBetween p q = true := by
  rw [binaryBetween_iff_depth]
  rintro ⟨i,j⟩ hm
  exact no_conflict h hm

private def fastPair (full : Bool) (p q : Pose) : Bool :=
  (occupancy p &&& occupancy q == 0) &&
    (actual full p &&& forbidden full q == 0) &&
    (actual full q &&& forbidden full p == 0)

def fullPair (p q : Pose) : Bool := fastPair true p q
def binaryPair (p q : Pose) : Bool := fastPair false p q

theorem fullPair_sound {p q : Pose} (h : fullPair p q = true) :
    compatible fullBetween p q = true := by
  simp only [fullPair, fastPair, compatible, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨⟨separate h.1.1,full_rule h.1.2⟩,full_rule h.2⟩

theorem binaryPair_sound {p q : Pose} (h : binaryPair p q = true) :
    compatible binaryBetween p q = true := by
  simp only [binaryPair, fastPair, compatible, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨⟨separate h.1.1,binary_rule h.1.2⟩,binary_rule h.2⟩

def fullCandidate (p : Pose) : Bool :=
  (determinant p.h == 1 || determinant p.h == -1) && touchesRoot p &&
  (actual true root &&& forbidden true p == 0)

def binaryCandidate (p : Pose) : Bool :=
  determinant p.h == 1 && touchesRoot p && (actual false root &&& forbidden false p == 0)

theorem fullCandidate_sound {p : Pose} (h : fullCandidate p = true) :
    p ∈ fullPool := by
  simp only [fullCandidate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact (mem_fullPool_iff p).mpr ⟨h.1.1, (touchesRoot_iff p).mp h.1.2, full_rule h.2⟩

theorem binaryCandidate_sound {p : Pose} (h : binaryCandidate p = true) :
    p ∈ binaryPool := by
  simp only [binaryCandidate, Bool.and_eq_true, beq_iff_eq] at h
  exact (mem_binaryPool_iff p).mpr ⟨h.1.1, (touchesRoot_iff p).mp h.1.2, binary_rule h.2⟩

private def pairsOK (pair : Pose → Pose → Bool) : List Pose → Bool
  | [] => true
  | p :: ps => ps.all (pair p) && pairsOK pair ps

private def witness (eligible : Pose → Bool) (pair : Pose → Pose → Bool)
    (s : List Pose) : Bool :=
  s.all eligible && (ring.all fun x => s.any fun p => (cells p).contains x) &&
    pairsOK pair s

def fullWitness (s : List Pose) : Bool := witness fullCandidate fullPair s
def binaryWitness (s : List Pose) : Bool := witness binaryCandidate binaryPair s

private theorem pairsOK_sound {rule pair : Pose → Pose → Bool} {s : List Pose}
    (correct : ∀ {p q}, pair p q = true → compatible rule p q = true)
    (h : pairsOK pair s = true) :
    s.Pairwise (Covers.compatible cells (fun p q => rule p q = true)) := by
  induction s with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
    exact List.pairwise_cons.mpr
      ⟨fun q hq => compatible_iff.mp (correct (List.all_eq_true.mp hp q hq)), ih ht⟩

private theorem witness_sound {eligible : Pose → Bool} {rule pair : Pose → Pose → Bool}
    {pool s : List Pose}
    (inPool : ∀ {p}, eligible p = true → p ∈ pool)
    (near : ∀ p, p ∈ pool → FaceNeighbor p)
    (correct : ∀ {p q}, pair p q = true → compatible rule p q = true)
    (h : witness eligible pair s = true) :
    Covers.Cover cells (fun p q => rule p q = true) ring pool s := by
  simp only [witness, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.contains_iff_mem] at h
  obtain ⟨⟨hp,hc⟩,ht⟩ := h
  refine ⟨fun p hm => inPool (hp p hm), ?_, hc, pairsOK_sound correct ht⟩
  intro p hmem
  obtain ⟨hd,v,hv,n,hv',hx⟩ := near p (inPool (hp p hmem))
  exact ⟨_, (mem_ring_iff _).mpr ⟨fun h' => hd _ h' hx,v,hv,n,hv',rfl⟩, hx⟩

theorem fullWitness_sound {s : List Pose} (h : fullWitness s = true) :
    Covers.Cover cells (fun p q => fullBetween p q = true) ring fullPool s :=
  witness_sound fullCandidate_sound (fun p hp => ((mem_fullPool_iff p).mp hp).2.1)
    fullPair_sound h

theorem binaryWitness_sound {s : List Pose} (h : binaryWitness s = true) :
    Covers.Cover cells (fun p q => binaryBetween p q = true) ring binaryPool s :=
  witness_sound binaryCandidate_sound (fun p hp => ((mem_binaryPool_iff p).mp hp).2.1)
    binaryPair_sound h

end Chair.Census
