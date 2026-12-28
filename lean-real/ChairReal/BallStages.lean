import ChairReal.BallRejectSound
import ChairReal.BallOptions

/-! # Combining the elimination certificates

Each batch uses only the forbidden pairs established in earlier rounds.
The parallel list of removal witnesses checks the passage from each
demand list to its shorter successor. The final list is an upper bound
on every directed filling pose.
-/
namespace Chair.BallTopology.Search
open Chair.BallSteps Chair.Dissection Chair.Census Chair.Contacts Chair.BallPacking

abbrev Batch := List (Pose × Row × List Row)

def Eliminated (D : List Pose) (L : Cell → List Pose) : Prop :=
  Offers choices → Dead D ∧ Offers L

theorem start_elimination : Eliminated [] choices :=
  fun h => ⟨by simp [Dead],h⟩

def runBatch (D : List Pose) (L : Cell → List Pose) (B : Batch) : Bool :=
  B.all fun x => rejects D L x.1 x.2

theorem batch_ok {D : List Pose} {L : Cell → List Pose} {B : Batch}
    (h : Eliminated D L) (k : runBatch D L B) :
    Offers choices → Dead (B.map Prod.fst) := by
  intro start g hg
  obtain ⟨⟨p,c⟩,m,rfl⟩ := List.mem_map.mp hg
  exact reject_sound (h start).1 (h start).2 p c (List.all_eq_true.mp k _ m)

theorem combine_dead {a b : List Pose} (ha : Offers choices → Dead a)
    (hb : Offers choices → Dead b) : Offers choices → Dead (a ++ b) := by
  intro start p hp
  rcases List.mem_append.mp hp with m|m
  · exact ha start _ m
  · exact hb start _ m

def checkLists (D : List Pose) (L M : Cell → List Pose) (codes : Cell → List Nat) : Bool :=
  demands.all fun d => remain D [root] (L d) (codes d) == M d

theorem shorten {D E : List Pose} {L M : Cell → List Pose}
    (h : Eliminated D L) (k : Offers choices → Dead E)
    (codes : Cell → List Nat) (ok : checkLists E L M codes) :
    Eliminated E M := by
  intro start
  refine ⟨k start,?_⟩
  intro T t d hd
  obtain ⟨q,m,hq,a⟩ := (h start).2 T t d hd
  have e := beq_iff_eq.mp (List.all_eq_true.mp ok d hd)
  rw [← e]
  exact ⟨q,keep_owner (k start) t (by simp [Occurs,t.origin]) hq _ _ m,hq,a⟩

theorem end_elimination {D : List Pose} {L : Cell → List Pose}
    (h : Eliminated D L) (sub : demands.all fun d => (L d).all fun p => live30.contains p)
    (init : Offers choices) : Valid live30 := by
  intro T t p hp hit
  simp only [hits,owns,List.any_eq_true,beq_iff_eq,root_cell] at hit
  obtain ⟨d,hd,a,ha,e⟩ := hit
  obtain ⟨q,hq,oq,k⟩ := (h init).2 T t d hd
  simp only [owns,List.any_eq_true,beq_iff_eq] at k
  obtain ⟨b,hb,f⟩ := k
  have same := t.apart p hp q oq a ha b hb (e.trans f.symm)
  rw [same]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp sub d hd) q hq)

end Chair.BallTopology.Search
