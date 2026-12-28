import ChairReal.BallFinalTables

/-!
# From 30 directed contacts to a full macro ring

The checker follows the case splits recorded in BallFinalTables. It first
uses single demands to prove that one of 21 patches occurs around the root.
Recentring gives the same alternatives around every member of a patch.
Thirteen patches already have the required ring owners. Of the others,
one needs a single such split and seven need two.

The only premise of `final_rule` is that the list of 30 contacts contains
every possible directed owner. No completeness assumption is made about
the tables of patches.
-/

namespace Chair.BallTopology.Search.Final
open Chair.BallSteps Chair.Dissection Chair.Census Chair.Contacts Chair.BallPacking

/-- Check one subtree per option and reject a missing or extra subtree. -/
def parallel {α : Type} (f : α → Cert → Bool) : List α → List Cert → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && parallel f xs ys
  | _, _ => false

def placement (s : List Pose) (i : Nat) : Pose := s[i]?.getD root
def cube (i : Nat) : Cell := paper[i]?.getD ⟨0,0,0⟩

/-- Fuel limits tree depth. An `ask` branches over every relative owner at
a specified demand. An `expand` branches over every patch in the basis. -/
def verify (basis goal : List (List Pose)) : Nat → List Pose → Cert → Bool
  | 0, _, _ => false
  | _+1, s, .clash i j a b =>
    let p := placement s i
    let q := placement s j
    !(p == q) && (cell p (small (cube a)) == cell q (small (cube b)))
  | _+1, s, .forbid i j =>
    let p := placement s i
    let q := placement s j
    !(p == q) && !(directed live30 p q)
  | _+1, s, .choose i =>
    match goal[i]? with
    | none => false
    | some w => w.all s.contains
  | n+1, s, .ask i j cs =>
    match slotData[j]? with
    | none => false
    | some row => parallel (fun q => verify basis goal n (s ++ [composePose (placement s i) q]))
        row.2 cs
  | n+1, s, .expand i cs =>
    parallel (fun w => verify basis goal n (s ++ w.map (composePose (placement s i)))) basis cs

def checkSlots : Bool :=
  slotData.all fun row => demands.contains row.1 &&
    (live30.filter fun q => sites.contains (cell (inversePose q) (small row.1))).all row.2.contains

section Checks
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem check_slots : checkSlots := by decide +kernel

private theorem check_root : verify [[]] patterns 16 [root] rootTree := by decide +kernel

private theorem check_expand :
    parallel (verify patterns enlarged 3) patterns completions := by decide +kernel

private theorem check_ring : enlarged.all ringTest := by decide +kernel

end Checks

private theorem parallel_ok {α : Type} {f : α → Cert → Bool} {xs : List α} {ys : List Cert}
    (h : parallel f xs ys) {x : α} (hx : x ∈ xs) : ∃ c, f x c := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp [parallel] at h
    | cons b bs =>
      have hh := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b,hh.1⟩
      · exact ih hh.2 hx

variable {T : Pose → Prop} {s : List Pose}

private theorem placement_ok (t : Neighborhood T) (m : Occurs T s) (i : Nat) :
    T (placement s i) := by
  unfold placement
  cases h : s[i]? with
  | none => exact t.origin
  | some p => exact m p (List.mem_of_getElem? h)

private theorem cube_ok (i : Nat) : cube i ∈ paper := by
  unfold cube
  cases h : paper[i]? with
  | none => decide +kernel
  | some a => exact List.mem_of_getElem? h

private theorem slot_ok (v : Valid live30) (t : Neighborhood T) {p : Pose} (hp : T p)
    {row : Cell × List Pose} (hm : row ∈ slotData) :
    ∃ q ∈ row.2, T (composePose p q) := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check_slots _ hm)
  obtain ⟨q,hq,ho⟩ := options_ok v t (patch := []) (by simp [Occurs]) hp
    (List.contains_iff_mem.mp h.1)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  exact ⟨u,List.contains_iff_mem.mp (List.all_eq_true.mp h.2 _ hu),ho⟩

/-- In the frame of each member, at least one listed patch occurs. -/
private def Available (basis : List (List Pose)) (T : Pose → Prop) : Prop :=
  ∀ p, T p → ∃ w ∈ basis, Occurs T (w.map (composePose p))

/-- Follow genuine owners down the certificate. Rejection leaves contradict
the packing or the directed-contact bound. Each live leaf checks a subset,
so an unneeded part of a continuation can be dropped. -/
private theorem verify_ok (v : Valid live30) (t : Neighborhood T)
    {basis goal : List (List Pose)} (b : Available basis T)
    {n : Nat} {c : Cert} (m : Occurs T s) (ok : verify basis goal n s c) :
    ∃ w ∈ goal, Occurs T w := by
  induction n generalizing s c with
  | zero => simp [verify] at ok
  | succ n ih =>
    cases c with
    | clash i j a d =>
      rw [verify] at ok
      have k := Bool.and_eq_true_iff.mp ok
      have e := t.apart _ (placement_ok t m i) _ (placement_ok t m j)
        _ (cube_ok a) _ (cube_ok d) (beq_iff_eq.mp k.2)
      exact False.elim (bne_iff_ne.mp k.1 e)
    | forbid i j =>
      rw [verify] at ok
      have k := Bool.and_eq_true_iff.mp ok
      have u := coexist_ok v t (placement_ok t m i) (placement_ok t m j)
      simp [coexist,bne_iff_ne.mp k.1,Bool.not_eq_true' _ ▸ k.2] at u
    | choose i =>
      rw [verify] at ok
      split at ok
      · contradiction
      · rename_i w e
        exact ⟨w,List.mem_of_getElem? e,fun p hp =>
          m p (List.contains_iff_mem.mp (List.all_eq_true.mp ok p hp))⟩
    | ask i j cs =>
      rw [verify] at ok
      split at ok
      · contradiction
      · rename_i row e
        obtain ⟨q,hq,h⟩ := slot_ok v t (placement_ok t m i) (List.mem_of_getElem? e)
        obtain ⟨d,hd⟩ := parallel_ok ok hq
        refine ih ?_ hd
        intro p hp
        rcases List.mem_append.mp hp with a | a
        · exact m _ a
        · rwa [List.mem_singleton.mp a]
    | expand i cs =>
      rw [verify] at ok
      obtain ⟨w,hw,h⟩ := b _ (placement_ok t m i)
      obtain ⟨d,hd⟩ := parallel_ok ok hw
      exact ih (fun p hp => (List.mem_append.mp hp).elim (m p) (h p)) hd

private theorem pattern_ok (v : Valid live30) (t : Neighborhood T) :
    ∃ w ∈ patterns, Occurs T w :=
  verify_ok v t (fun _ _ => ⟨[],by simp,by simp [Occurs]⟩)
    (by simp [Occurs,t.origin]) check_root

/-- Some listed enlargement really occurs, including the owners added
by the last two rounds of branching. -/
theorem enlarged_ok (v : Valid live30) (t : Neighborhood T) :
    ∃ w ∈ enlarged, Occurs T w := by
  obtain ⟨s,hs,m⟩ := pattern_ok v t
  obtain ⟨c,hc⟩ := parallel_ok check_expand hs
  refine verify_ok v t ?_ m hc
  intro p hp
  obtain ⟨w,hw,h⟩ := pattern_ok v (around t hp)
  refine ⟨w,hw,?_⟩
  intro q hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  exact (h a ha).2

end Chair.BallTopology.Search.Final

namespace Chair.BallTopology.Search
open Chair.Dissection Chair.Contacts Final

/-- The 30 directed poses force legal owners of all 22 macro ring sites. -/
theorem final_rule (h : Valid live30) : NeighborhoodRule := by
  intro T t x hx
  obtain ⟨w,hw,m⟩ := enlarged_ok h t
  have hit := List.all_eq_true.mp (List.all_eq_true.mp check_ring _ hw) x hx
  simp only [List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem] at hit
  obtain ⟨r,hr,a,b⟩ := hit
  exact ⟨r,hr,a,m _ b⟩

end Chair.BallTopology.Search
