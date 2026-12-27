import Chair.Pivot

/-!
# Local witnesses for rejecting a candidate in a shell search

An exclusion must point to two occupied cells with equal centers, or to
a pair of coincident opposing panels that violate the matching rule.
The supplied path and panel indices are suggestions. The checker reconstructs
the two cell or face positions before accepting any exclusion.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

private def binaryOK (_ _ : Pose) (i j : Nat) := marked i == marked j

private def fullOK (p q : Pose) (i j : Nat) :=
  depth i == depth j && add (act p.h (beta i)) (act q.h (beta j)) == zero

private def conflict (ok : Pose → Pose → Nat → Nat → Bool)
    (p q : Pose) (i j : Nat) : Bool :=
  if i < 7 then
    match (cells p)[i]?, (cells q)[j]? with
    | some x, some y => x == y
    | _, _ => false
  else
    match (place p)[i-7]?, (place q)[j-7]? with
    | some a, some b => a.center == b.center && add a.normal b.normal == zero &&
        !(ok p q a.num b.num)
    | _, _ => false

/-- Decode a positive digit as a path index and two feature indices.
Indices 0 to 6 address cells, and 7 to 30 address panels. -/
private def reject (ok : Pose → Pose → Nat → Nat → Bool)
    (path : List Pose) (q : Pose) (digit : Nat) : Bool :=
  let n := digit - 1
  match path[n / 1024]? with
  | none => false
  | some p => conflict ok p q (n / 32 % 32) (n % 32)

def rejectFull := reject fullOK
def rejectBinary := reject binaryOK

private theorem conflict_safe {ok : Pose → Pose → Nat → Nat → Bool}
    {rule : Pose → Pose → Bool}
    (spec : ∀ p q, rule p q = (across p q).all fun e => ok p q e.1 e.2)
    {p q : Pose} (h : compatible rule p q = true) (i j : Nat) :
    conflict ok p q i j = false := by
  have hh := compatible_iff.mp h
  apply Bool.eq_false_iff.mpr
  intro he
  unfold conflict at he
  split at he
  · split at he
    · rename_i x y hx hy
      exact hh.2.2 _ (List.mem_of_getElem? hx) ((beq_iff_eq.mp he).symm ▸ List.mem_of_getElem? hy)
    · contradiction
  · split at he
    · rename_i a b ha hb
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at he
      have mem : (a.num,b.num) ∈ across p q := by
        refine List.mem_flatMap.mpr ⟨a,List.mem_of_getElem? ha,?_⟩
        refine List.mem_filterMap.mpr ⟨b,List.mem_of_getElem? hb,?_⟩
        exact if_pos he.1
      have hm := hh.1
      change rule p q = true at hm
      rw [spec] at hm
      exact Bool.noConfusion (he.2.symm.trans (List.all_eq_true.mp hm _ mem))
    · contradiction

private theorem reject_safe {ok : Pose → Pose → Nat → Nat → Bool}
    {rule : Pose → Pose → Bool}
    (spec : ∀ p q, rule p q = (across p q).all fun e => ok p q e.1 e.2)
    (path : List Pose) (q : Pose) (digit : Nat)
    (h : ∀ p ∈ path, compatible rule p q = true) :
    reject ok path q digit = false := by
  unfold reject
  dsimp only
  split
  · rfl
  · rename_i p he
    exact conflict_safe spec (h p (List.mem_of_getElem? he)) _ _

theorem rejectFull_safe (path : List Pose) (q : Pose) (digit : Nat)
    (h : ∀ p ∈ path, compatible fullBetween p q = true) :
    rejectFull path q digit = false :=
  reject_safe (ok := fullOK) (fun _ _ => rfl) path q digit h

theorem rejectBinary_safe (path : List Pose) (q : Pose) (digit : Nat)
    (h : ∀ p ∈ path, compatible binaryBetween p q = true) :
    rejectBinary path q digit = false :=
  reject_safe (ok := binaryOK) (fun _ _ => rfl) path q digit h

end Chair.Census
