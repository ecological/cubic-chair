import ChairReal.BallReject

/-!
# Soundness of the two-level elimination certificates

Every row posed on a patch of actual tiles retains an actual owner.
A collision code is checked using the two specified cubes. A forbidden
relative pose is applied after recentering the neighborhood at the
appropriate tile. The argument makes no assumptions about the origin
of the codes, their bounds, or their number.
-/

namespace Chair.BallTopology.Search
open Chair.BallSteps Chair.Dissection Chair.Census Chair.Contacts Chair.BallPacking

variable {D s : List Pose} {T : Pose → Prop} {L : Cell → List Pose} {p q : Pose}

private theorem lookup {α : Type} (xs : List α) (i : Nat) (fallback : α) :
    xs[i]?.getD fallback ∈ xs ∨ xs[i]?.getD fallback = fallback := by
  by_cases h : i < xs.length
  · rw [List.getElem?_eq_getElem h,Option.getD_some]
    exact Or.inl (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega),Option.getD_none]
    exact Or.inr rfl

private theorem cube_mem (i : Nat) : atCube i ∈ paper := by
  rcases lookup paper i ⟨0,0,0⟩ with h|h
  · exact h
  · rw [atCube,h]
    decide +kernel

private theorem demand_mem (i : Nat) : atDemand i ∈ demands := by
  rcases lookup demands i ⟨0,1,0⟩ with h|h
  · exact h
  · rw [atDemand,h]
    decide +kernel

private theorem tile_mem (t : Neighborhood T) (m : Occurs T s) (i : Nat) :
    T (atTile s i) := by
  rcases lookup s i root with h|h
  · exact m _ h
  · rw [atTile,h]
    exact t.origin

private theorem not_forbidden (blocked : Dead D) (t : Neighborhood T) (hp : T p) (hq : T q)
    {g : Pose} (hg : g ∈ D) (e : composePose p g = q) : False := by
  have a : relative p q = g := by
    rw [← e,relative,undo (t.signed _ hp)]
  exact blocked _ hg _ (around t hp) (a ▸ relative_mem t hp hq)

private theorem no_clash (blocked : Dead D) (t : Neighborhood T) (hp : T p) (hq : T q)
    (k : Nat) : clash D p q k ≠ true := by
  intro h
  unfold clash at h
  split at h
  · obtain ⟨ne,e⟩ := Bool.and_eq_true_iff.mp h
    have same := t.apart p hp q hq _ (cube_mem (k/56)) _ (cube_mem (k%56)) (eq_of_beq e)
    simp [same] at ne
  · split at h
    · contradiction
    · rename_i g eg
      have hg : g ∈ D := List.mem_of_getElem? eg
      split at h
      · exact not_forbidden blocked t hp hq hg (eq_of_beq h)
      · exact not_forbidden blocked t hq hp hg (eq_of_beq h)

theorem keep_owner (blocked : Dead D) (t : Neighborhood T) (m : Occurs T s)
    (hq : T q) (qs : List Pose) (ks : List Nat) (mem : q ∈ qs) :
    q ∈ remain D s qs ks := by
  induction qs generalizing ks with
  | nil => contradiction
  | cons a qs ih =>
    cases ks with
    | nil => exact mem
    | cons k ks =>
      rw [remain]
      rcases List.mem_cons.mp mem with rfl|tail
      · have safe := no_clash blocked t (tile_mem t m ((k-1)%4)) hq ((k-1)/4)
        split
        · rename_i h
          exact (safe (Bool.and_eq_true_iff.mp h).2).elim
        · exact List.mem_cons_self
      · split
        · exact ih ks tail
        · exact List.mem_cons_of_mem _ (ih ks tail)

private theorem row_owner (blocked : Dead D) (ok : Offers L)
    (t : Neighborhood T) (m : Occurs T s) (r : Row) :
    ∃ q ∈ ask D L s r, T q := by
  have hp := tile_mem t m (r.which / 7)
  obtain ⟨g,hg,ht,_⟩ := ok _ (around t hp) _ (demand_mem (r.which % 7))
  exact ⟨_,keep_owner blocked t m ht.2 _ _ (List.mem_map.mpr ⟨_,hg,rfl⟩),ht.2⟩

private theorem closed_rows (blocked : Dead D) (ok : Offers L)
    (t : Neighborhood T) (m : Occurs T s) (ps : List Pose) (rs : List Row)
    (closed : closeRows D L s ps rs) : ∀ p ∈ ps, ¬ T p := by
  induction ps generalizing rs with
  | nil => simp
  | cons a ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [closeRows] at closed
      obtain ⟨empty,tail⟩ := Bool.and_eq_true_iff.mp closed
      refine List.forall_mem_cons.mpr ⟨?_,ih rs tail⟩
      intro ha
      have ext : Occurs T (a :: s) := List.forall_mem_cons.mpr ⟨ha,m⟩
      obtain ⟨q,hq,_⟩ := row_owner blocked ok t ext r
      rw [List.isEmpty_iff.mp empty] at hq
      contradiction

/-- A checked certificate excludes the candidate in every rooted neighborhood. -/
theorem reject_sound {D : List Pose} (blocked : Dead D) {L : Cell → List Pose} (ok : Offers L)
    (g : Pose) (cert : Row × List Row) (h : rejects D L g cert) :
    ∀ T, Neighborhood T → ¬ T g := by
  intro T t hg
  have m : Occurs T [root,g] := by simp [Occurs,t.origin,hg]
  obtain ⟨q,hq,tq⟩ := row_owner blocked ok t m cert.1
  exact closed_rows blocked ok t m _ _ h q hq tq

end Chair.BallTopology.Search
