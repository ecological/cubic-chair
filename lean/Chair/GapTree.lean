import Chair.GapDefs
import Chair.Branch

/-!
# Refuting a proposed absent triple (§17)

At each branch all possible owners of an uncovered guaranteed site are
considered. A hint can omit an owner by showing a conflict with a previous
choice or by exhibiting an occupied or guaranteed cell sent into the
proposed gap. Every other owner needs its own recursively checked subtree.
The only successful termination is a branch with no remaining owners.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels

/-- Digits starting at 31 · 1024 name a forced cell. All smaller nonzero
digits have the usual cell or panel interpretation of rejectBinary. -/
def gapReject (D H : List Vec) (path : List Pose) (p : Pose) (digit : Nat) : Bool :=
  if digit < 31744 then rejectBinary path p digit
  else
    match (V ++ D)[digit - 31744]? with
    | none => false
    | some y => H.contains (cell p y)

def gapCheck (D H : List Vec) : Nat → List Pose → Tree → Bool
  | 0, _, _ => false
  | _ + 1, _, .leaf => false
  | fuel + 1, path, .branch x hints kids =>
    let ps := Sparse.binaryOwnersFor x
    let next := branchOwners ps hints
    D.contains x && ring.contains x && !sharesCell path x &&
      checkSkips (gapReject D H) path ps hints && (next.length == kids.length) &&
      (next.zip kids).all fun z => gapCheck D H fuel (z.1 :: path) z.2

variable {D H : List Vec} {ps path : List Pose} {p : Pose} {fuel h : Nat} {tr : Tree}

private theorem owner_not_rejected (hs : ∀ q ∈ path, compatible binaryBetween q p = true)
    (ha : ∀ y ∈ V ++ D, cell p y ∉ H) (k : Nat) :
    gapReject D H path p k = false := by
  unfold gapReject
  split
  · exact rejectBinary_safe path p k hs
  · split
    · rfl
    · rename_i y hy
      exact Bool.eq_false_iff.mpr fun hm =>
        ha y (List.mem_of_getElem? hy) (List.contains_iff_mem.mp hm)

private theorem actual_branch (hp : p ∈ ps)
    (hc : checkSkips (gapReject D H) path ps h = true)
    (safe : ∀ k, gapReject D H path p k = false) :
    p ∈ branchOwners ps h := by
  induction ps generalizing h with
  | nil => contradiction
  | cons q qs ih =>
    rw [checkSkips,Bool.and_eq_true] at hc
    rw [branchOwners]
    rcases List.mem_cons.mp hp with rfl | hm
    · have hz : h % 32768 = 0 := by simpa [safe] using hc.1
      simp [hz]
    · have step := ih hm hc.2
      split
      · exact List.mem_cons_of_mem _ step
      · exact step

/-- No finite bound on the size of A is needed. The induction follows
only the branch supplied by an actual owner. -/
private theorem no_branch (A : Pose → Prop)
    (cov : ∀ x ∈ D, ∃ p, A p ∧ x ∈ cells p)
    (pool : ∀ p, A p → p ∈ binaryPool)
    (pairs : ∀ p, A p → ∀ q, A q → p ≠ q → compatible binaryBetween p q = true)
    (avoid : ∀ p, A p → ∀ y ∈ V ++ D, cell p y ∉ H)
    (sub : ∀ p ∈ path, A p)
    (hc : gapCheck D H fuel path tr = true) : False := by
  induction fuel generalizing path tr with
  | zero => simp [gapCheck] at hc
  | succ fuel ih =>
    cases tr with
    | leaf => simp [gapCheck] at hc
    | branch x hints kids =>
      simp only [gapCheck, Bool.and_eq_true, List.contains_iff_mem,
        Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨hx,hr⟩,hfresh⟩,hskip⟩,hlen⟩,hchild⟩ := hc
      obtain ⟨p,hp,hxp⟩ := cov x hx
      have hs : ∀ q ∈ path, compatible binaryBetween q p = true := by
        intro q hq
        apply pairs q (sub q hq) p hp
        intro e
        subst q
        have h : sharesCell path x = true :=
          List.any_eq_true.mpr ⟨p,hq,List.contains_iff_mem.mpr hxp⟩
        exact Bool.noConfusion (hfresh.symm.trans h)
      have branch := actual_branch (Sparse.binary_owners x hr p (pool p hp) hxp)
        hskip (owner_not_rejected hs (avoid p hp))
      rw [← List.map_fst_zip (l₂ := kids) (Nat.le_of_eq hlen)] at branch
      obtain ⟨⟨q,c⟩,hm,rfl⟩ := List.mem_map.mp branch
      refine ih (tr := c) (path := q :: path) ?_ (hchild _ hm)
      intro r h
      rcases List.mem_cons.mp h with rfl|hh
      · exact hp
      · exact sub _ hh

theorem gapCheck_sound (hc : gapCheck D H fuel [] tr = true) : Impossible D H := by
  intro A cov pool pairs avoid
  exact no_branch A cov pool pairs avoid (by simp) hc

/-- A short list of unordered triples suffices once the list itself has
been checked against all six directions at every target site. -/
theorem pass_of_triples {E : List Vec} {tests : List (List Vec)}
    (covers : ∀ x ∈ E, ∀ n ∈ normals, (∀ y ∈ V ++ D, y ∉ triple x n) →
      ∃ H ∈ tests, H.Perm (triple x n))
    (fails : ∀ H ∈ tests, Impossible D H) : Pass D E := by
  intro x hx n hn h A cov pool pairs avoid
  obtain ⟨H,hH,e⟩ := covers x hx n hn h
  exact fails H hH A cov pool pairs fun p hp y hy hm => avoid p hp y hy (e.mem_iff.mp hm)

end Chair.Census
