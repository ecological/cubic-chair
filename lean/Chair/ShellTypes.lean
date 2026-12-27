import Chair.ExampleStats

/-!
# Shell types for Lemma 1

The numerical checks in this file use the proposed finite tables.
The transfer lemmas explicitly require that all search answers are
represented. They do not infer exhaustiveness by inspecting witnesses.
Every property transported here is invariant under reordering a shell.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

/-- Axial center displacements, in units of grid spacing. -/
def axialSteps : List Vec := normals.map twice

/-- The missing cell of p has doubled center 2d + R(1,1,1). -/
def fillsHole (p : Pose) : Bool := V.contains (cell p ones)

/-- Axial neighbors, diagonal neighbors and neighbor holes filled by the root. -/
def shellSignature (s : List Pose) : Nat × Nat × Nat :=
  ((s.filter fun p => axialSteps.contains p.d).length,
   (s.filter fun p => corners.contains p.d).length,
   (s.filter fillsHole).length)

/-- In both outer cases the axial neighbors are all present. The positive
diagonal occurs as well. In the core case all eight diagonals occur, and
the hole test recovers the seven stated child poses with multiplicity. -/
def Classified (s : List Pose) : Prop :=
  (s.map Pose.d).Nodup ∧
  (∀ p ∈ s, p.d ∈ axialSteps ∨ p.d ∈ corners) ∧
  (((shellSignature s = (6,1,0) ∨ shellSignature s = (6,2,1)) ∧
     (∀ x ∈ axialSteps, x ∈ s.map Pose.d) ∧ ones ∈ s.map Pose.d) ∨
   (shellSignature s = (0,8,7) ∧ (s.map Pose.d).Perm corners ∧
     (s.filter fillsHole).Perm (K.erase root)))

def countSignature (ss : List (List Pose)) (sig : Nat × Nat × Nat) : Nat :=
  (ss.filter fun s => shellSignature s == sig).length

theorem shellSignature_perm {s t : List Pose} (e : s.Perm t) :
    shellSignature s = shellSignature t := by
  unfold shellSignature
  rw [(e.filter (fun p => axialSteps.contains p.d)).length_eq,
      (e.filter (fun p => corners.contains p.d)).length_eq,
      (e.filter fillsHole).length_eq]

theorem Classified.perm {s t : List Pose} (hs : Classified s) (e : s.Perm t) :
    Classified t := by
  have ed := e.map Pose.d
  obtain ⟨nd, legal, cases⟩ := hs
  refine ⟨ed.nodup nd, fun p hp => legal p (e.mem_iff.mpr hp), ?_⟩
  rw [← shellSignature_perm e]
  rcases cases with ⟨sig,ax,h⟩ | ⟨sig,diag,h⟩
  · exact .inl ⟨sig,fun x hx => ed.mem_iff.mp (ax x hx),ed.mem_iff.mp h⟩
  · exact .inr ⟨sig,ed.symm.trans diag,(e.symm.filter fillsHole).trans h⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

theorem Examples.full_proper : ∀ p ∈ used Examples.full, determinant p.h = 1 := by
  decide +kernel

theorem Examples.retained_classification :
    ∀ s ∈ retained Examples.binary, Classified s := by
  unfold Classified
  decide +kernel

theorem Examples.type_counts :
    countSignature (retained Examples.binary) (6,1,0) = 128 ∧
    countSignature (retained Examples.binary) (6,2,1) = 16 ∧
    countSignature (retained Examples.binary) (0,8,7) = 1 := by
  decide +kernel

set_option maxRecDepth 800
set_option maxHeartbeats 500000

/-- Exhaustion of the full-rule table excludes every improper pose. -/
theorem full_proper_of_represents (h : Represents fullShells Examples.full) :
    ∀ s ∈ fullShells, ∀ p ∈ s, determinant p.h = 1 := by
  intro s hs p hp
  have hm : p ∈ used fullShells :=
    List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨s,hs,hp⟩)
  exact Examples.full_proper p (h.used_subset hm)

/-- Only the direction from the search to the examples is needed for
structural conclusions about all retained shells. -/
theorem classified_of_represents
    (h : Represents (retained binaryShells) (retained Examples.binary)) :
    ∀ s ∈ retained binaryShells, Classified s := by
  intro s hs
  obtain ⟨t,ht,e⟩ := h s hs
  exact (Examples.retained_classification t ht).perm e.symm

theorem Represents.countSignature_le {ws ss : List (List Pose)} (h : Represents ws ss)
    (hd : ws.Pairwise (fun p q => ¬ p.Perm q)) (sig : Nat × Nat × Nat) :
    countSignature ws sig ≤ countSignature ss sig := by
  let f := fun s => shellSignature s == sig
  have hf : Represents (ws.filter f) (ss.filter f) := by
    intro s hs
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hs
    obtain ⟨t,ht,e⟩ := h s ha
    refine ⟨t,List.mem_filter.mpr ⟨ht,?_⟩,e⟩
    unfold f at hb ⊢
    rw [← shellSignature_perm e]
    exact hb
  exact hf.length_le (hd.filter f)

private theorem retained_distinct {xs : List (List Pose)}
    (hd : xs.Pairwise (fun p q => ¬ p.Perm q)) :
    (retained xs).Pairwise (fun p q => ¬ p.Perm q) :=
  hd.filter _

private theorem transport_counts {xs ys : List (List Pose)}
    (h : Represents xs ys) (back : Represents ys xs)
    (hd : xs.Pairwise (fun p q => ¬ p.Perm q))
    (he : ys.Pairwise (fun p q => ¬ p.Perm q))
    (counts : countSignature ys (6,1,0) = 128 ∧
       countSignature ys (6,2,1) = 16 ∧ countSignature ys (0,8,7) = 1) :
    countSignature xs (6,1,0) = 128 ∧
    countSignature xs (6,2,1) = 16 ∧ countSignature xs (0,8,7) = 1 := by
  have eq (sig) : countSignature xs sig = countSignature ys sig :=
    Nat.le_antisymm (h.countSignature_le hd sig) (back.countSignature_le he sig)
  exact ⟨(eq (6,1,0)).trans counts.1, (eq (6,2,1)).trans counts.2.1,
    (eq (0,8,7)).trans counts.2.2⟩

/-- Exact multiplicities need *both* directions and absence of repetitions.
The representation from examples to search follows by reversal from any
proof that all proposed binary shells are valid covers. -/
theorem type_counts_of_represents
    (h : Represents (retained binaryShells) (retained Examples.binary))
    (back : Represents (retained Examples.binary) (retained binaryShells)) :
    countSignature (retained binaryShells) (6,1,0) = 128 ∧
    countSignature (retained binaryShells) (6,2,1) = 16 ∧
    countSignature (retained binaryShells) (0,8,7) = 1 := by
  exact transport_counts h back (retained_distinct binaryShells_unique)
    (retained_distinct Examples.binary_distinct) Examples.type_counts

/-- In the core case every one of the seven partners and only those
partners has its missing cell occupied by the root. -/
theorem Classified.core_partners {s : List Pose} (hs : Classified s)
    (hc : shellSignature s = (0,8,7)) :
    (s.filter fillsHole).Perm (K.erase root) := by
  rcases hs.2.2 with ⟨hout,_,_⟩ | ⟨_,_,hp⟩
  · simp [hc] at hout
  · exact hp

/-- The registered grid model supplies the actual shell of a root. -/
theorem GridTiling.classified_shell {T : Pose → Prop}
    (t : GridTiling rotations binaryBetween T) (hr : T root)
    (h : Represents (retained binaryShells) (retained Examples.binary)) :
    ∃ s, Classified s ∧ ∀ p, p ∈ s ↔ T p ∧ FaceNeighbor p := by
  obtain ⟨s,hs,hm⟩ := t.retained_shell hr
  exact ⟨s,classified_of_represents h s hs,hm⟩

theorem GridTiling.proper_neighbor {T : Pose → Prop}
    (t : GridTiling allFrames fullBetween T) (hr : T root)
    (h : Represents fullShells Examples.full)
    {p : Pose} (ht : T p) (hp : FaceNeighbor p) : determinant p.h = 1 := by
  obtain ⟨s,hs,hm⟩ := t.full_shell hr
  exact full_proper_of_represents h s hs p ((hm p).mpr ⟨ht,hp⟩)

end Chair.Census
