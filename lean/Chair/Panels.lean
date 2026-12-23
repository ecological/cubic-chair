import Chair.Dissection

/-!
# Equality labels for the prescribed frames (Proposition 5, finite part)

All coordinates below are doubled. Build the panel indices from the chair,
enumerate the shared squares from the eight poses, and classify the labels
with no assumption about the size of the alphabet. Panel numbers start at 1.
The last sentence of Proposition 5 also needs global aperiodicity (Theorem C).
-/

namespace Chair.Panels
open Chair.Dissection

def normals : List Vec :=
  [⟨-1,0,0⟩, ⟨1,0,0⟩, ⟨0,-1,0⟩, ⟨0,1,0⟩, ⟨0,0,-1⟩, ⟨0,0,1⟩]

/-- A panel consists of its doubled cell center and its outward unit normal. -/
def panels : List (Vec × Vec) :=
  V.flatMap fun v => normals.filterMap fun n =>
    if add v (twice n) ∈ V then none else some (v,n)

def indices : List Nat := (panels.zipIdx 1).map Prod.snd
def marked (i : Nat) : Bool := [3,6,8,10,14,18,23,24].contains i

structure Face where
  center : Vec
  normal : Vec
  num : Nat

def place (a : Pose) : List Face := (panels.zipIdx 1).map fun ((v,n),i) =>
  ⟨cell a (add v n), act a.h n, i⟩

def across (a b : Pose) : List (Nat × Nat) :=
  (place a).flatMap fun x => (place b).filterMap fun y =>
    if x.center = y.center ∧ add x.normal y.normal = (⟨0,0,0⟩ : Vec)
    then some (x.num,y.num) else none

def joins : List Pose → List (Nat × Nat)
  | [] => []
  | p :: rest => (rest.flatMap (across p)) ++ joins rest

def seams := joins K

theorem numbering : indices =
    [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] := by
  decide +kernel

/-- A cache for the 48 pairs, including repeated pairs and loops. -/
def table : List (Nat × Nat) := [
  (6,6), (13,20), (20,13), (8,6), (12,13), (22,20), (14,6), (17,20),
  (21,13), (11,1), (19,2), (24,3), (14,14), (17,21), (21,17), (8,8),
  (12,22), (22,12), (11,5), (19,4), (24,6), (8,8), (12,22), (22,12),
  (14,14), (17,21), (21,17), (11,7), (19,9), (24,8), (11,12), (19,13),
  (24,10), (14,14), (17,21), (21,17), (8,8), (12,22), (22,12), (11,16),
  (19,15), (24,14), (11,20), (19,17), (24,18), (11,21), (19,22), (24,23)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem recover_table : seams = table := by decide +kernel

theorem seam_count : seams.length = 48 := by
  rw [recover_table]
  decide +kernel

set_option maxRecDepth 5000 in
theorem label_check : ∀ e ∈ table, e.1 ∈ indices ∧ e.2 ∈ indices ∧
    marked e.1 = marked e.2 := by
  rw [numbering]
  decide +kernel

def Compatible {α : Type u} (f : Nat → α) : Prop :=
  ∀ p ∈ seams, f p.1 = f p.2

theorem binary_matches : Compatible marked := by
  intro e he
  rw [recover_table] at he
  exact (label_check e he).2.2

/-- The two labels may coincide. The condition concerns only the 24 valid indices. -/
theorem classification {α : Type u} (f : Nat → α) :
    Compatible f ↔ ∀ i ∈ indices, f i = if marked i then f 3 else f 1 := by
  constructor
  · intro h i hi
    unfold Compatible at h
    rw [recover_table] at h
    have e : ∀ a b : Nat, (a,b) ∈ table → f a = f b := fun a b hab => h (a,b) hab
    have h11 : f 11 = f 1 := (e 11 1 (by decide))
    have h24 : f 24 = f 3 := (e 24 3 (by decide))
    have h5 : f 5 = f 1 := (e 11 5 (by decide)).symm.trans h11
    have h6 : f 6 = f 3 := (e 24 6 (by decide)).symm.trans h24
    have h7 : f 7 = f 1 := (e 11 7 (by decide)).symm.trans h11
    have h8 : f 8 = f 3 := (e 24 8 (by decide)).symm.trans h24
    have h12 : f 12 = f 1 := (e 11 12 (by decide)).symm.trans h11
    have h10 : f 10 = f 3 := (e 24 10 (by decide)).symm.trans h24
    have h22 : f 22 = f 1 := (e 12 22 (by decide)).symm.trans h12
    have h16 : f 16 = f 1 := (e 11 16 (by decide)).symm.trans h11
    have h14 : f 14 = f 3 := (e 24 14 (by decide)).symm.trans h24
    have h20 : f 20 = f 1 := (e 11 20 (by decide)).symm.trans h11
    have h18 : f 18 = f 3 := (e 24 18 (by decide)).symm.trans h24
    have h21 : f 21 = f 1 := (e 11 21 (by decide)).symm.trans h11
    have h19 : f 19 = f 1 := (e 19 22 (by decide)).trans h22
    have h23 : f 23 = f 3 := (e 24 23 (by decide)).symm.trans h24
    have h13 : f 13 = f 1 := (e 13 20 (by decide)).trans h20
    have h17 : f 17 = f 1 := (e 17 20 (by decide)).trans h20
    have h2 : f 2 = f 1 := (e 19 2 (by decide)).symm.trans h19
    have h4 : f 4 = f 1 := (e 19 4 (by decide)).symm.trans h19
    have h9 : f 9 = f 1 := (e 19 9 (by decide)).symm.trans h19
    have h15 : f 15 = f 1 := (e 19 15 (by decide)).symm.trans h19
    simp only [numbering, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · rfl
    · exact h2
    · rfl
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · exact h16
    · exact h17
    · exact h18
    · exact h19
    · exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h24
  · intro h e he
    rw [recover_table] at he
    obtain ⟨hi,hj,hm⟩ := label_check e he
    rw [h _ hi, h _ hj, hm]

end Chair.Panels
