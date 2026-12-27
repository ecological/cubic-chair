import Chair.CensusTransfer

/-!
# Upper bounds by branching certificates for Lemma 1

At a branch, choose any uncovered exterior cell. Read one base-32768 digit
per candidate owner, starting with the least significant digit. Zero takes
the next child. A nonzero digit must certify that the candidate conflicts
with a pose already chosen. A branch with no children therefore certifies a
dead end. A leaf, in contrast, must cover the entire ring.

For an upper bound we can allow extra candidate owners, extra leaves, and
branches which will never be used by an actual shell. Checking requires
only that no real owner is omitted and no consistent choice is rejected.
The pivot order need not agree with that of the optimized search.
-/

namespace Chair.Census
open Chair.Dissection

inductive Tree where
  | leaf
  | branch (x : Vec) (hints : Nat) (children : List Tree)

/-- Owners requiring a child, in the order of the supplied table. -/
def branchOwners : List Pose → Nat → List Pose
  | [], _ => []
  | p :: ps, h =>
    let rest := branchOwners ps (h / 32768)
    if h % 32768 = 0 then p :: rest else rest

/-- Every omitted owner needs a valid conflict witness. -/
def checkSkips (reject : List Pose → Pose → Nat → Bool) (path : List Pose) :
    List Pose → Nat → Bool
  | [], h => h == 0
  | p :: ps, h =>
    (h % 32768 == 0 || reject path p (h % 32768)) &&
      checkSkips reject path ps (h / 32768)

def sharesCell (path : List Pose) (x : Vec) : Bool :=
  path.any fun p => (cells p).contains x

/-- Fuel counts levels, including the terminal node. Exhaustion is an error. -/
def branchCheck (ownersFor : Vec → List Pose) (reject : List Pose → Pose → Nat → Bool) :
    Nat → List Pose → Tree → Bool
  | 0, _, _ => false
  | _ + 1, path, .leaf => ring.all (sharesCell path)
  | fuel + 1, path, .branch x h kids =>
    let candidates := ownersFor x
    let chosen := branchOwners candidates h
    ring.contains x && !sharesCell path x &&
      checkSkips reject path candidates h && (chosen.length == kids.length) &&
      (chosen.zip kids).all fun z =>
        branchCheck ownersFor reject fuel (z.1 :: path) z.2

def leafCount : Nat → Tree → Nat
  | 0, _ => 0
  | _ + 1, .leaf => 1
  | fuel + 1, .branch _ _ kids => (kids.map (leafCount fuel)).sum

private def rowsAt (ownersFor : Vec → List Pose) :
    Nat → List Pose → Tree → List (List Pose)
  | 0, _, _ => []
  | _ + 1, path, .leaf => [path]
  | fuel + 1, path, .branch x h kids =>
    ((branchOwners (ownersFor x) h).zip kids).flatMap fun z =>
      rowsAt ownersFor fuel (z.1 :: path) z.2

variable {pool path s : List Pose} {rule : Pose → Pose → Bool}
  {ownersFor : Vec → List Pose} {reject : List Pose → Pose → Nat → Bool}
  {fuel : Nat} {tr : Tree}

private theorem survives {ps : List Pose} {p : Pose} {h : Nat} (hp : p ∈ ps)
    (hc : checkSkips reject path ps h = true)
    (hsafe : ∀ hint, reject path p hint = false) : p ∈ branchOwners ps h := by
  induction ps generalizing h with
  | nil => contradiction
  | cons q qs ih =>
    rw [checkSkips, Bool.and_eq_true] at hc
    rw [branchOwners]
    rcases List.mem_cons.mp hp with rfl | hm
    · have hd : h % 32768 = 0 := by simpa [hsafe] using hc.1
      simp [hd]
    · have ht := ih hm hc.2
      split
      · exact List.mem_cons_of_mem _ ht
      · exact ht

private theorem rows_length (hc : branchCheck ownersFor reject fuel path tr = true) :
    (rowsAt ownersFor fuel path tr).length = leafCount fuel tr := by
  induction fuel generalizing path tr with
  | zero => simp [branchCheck] at hc
  | succ n ih =>
    cases tr with
    | leaf => rfl
    | branch x h kids =>
      simp only [branchCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
      let chosen := branchOwners (ownersFor x) h
      have eq : chosen.length = kids.length := hc.1.2
      rw [rowsAt, leafCount, List.length_flatMap]
      apply congrArg List.sum
      calc
        _ = (chosen.zip kids).map (fun z => leafCount n z.2) := by
          apply List.map_congr_left
          intro z hz
          exact ih (hc.2 z hz)
        _ = kids.map (leafCount n) := by
          have he := List.map_snd_zip (l₁ := chosen) (l₂ := kids) (Nat.le_of_eq eq.symm)
          simpa only [List.map_map, Function.comp_def] using congrArg (List.map (leafCount n)) he

private theorem different_compatible
    (hs : Covers.Cover cells (fun p q => rule p q = true) ring pool s)
    {q p : Pose} (hq : q ∈ s) (hp : p ∈ s) (hne : p ≠ q) :
    compatible rule q p = true := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hq
  have e := List.perm_middle (l₁ := a) (l₂ := b) (a := q)
  have hc := (List.pairwise_cons.mp (hs.perm e).pairs).1
  exact compatible_iff.mpr (hc p ((List.mem_cons.mp (e.mem_iff.mp hp)).resolve_left hne))

private theorem leaf_perm
    (hs : Covers.Cover cells (fun p q => rule p q = true) ring pool s)
    (sub : path ⊆ s) (nd : path.Nodup) (hc : ring.all (sharesCell path) = true) :
    s.Perm path := by
  simp only [List.all_eq_true, sharesCell, List.any_eq_true, List.contains_iff_mem] at hc
  have eq (p : Pose) : p ∈ s ↔ p ∈ path := by
    refine ⟨?_, fun hp => sub hp⟩
    intro hp
    obtain ⟨x,hx,hp'⟩ := hs.relevant p hp
    obtain ⟨q,hq,hq'⟩ := hc x hx
    obtain ⟨_, _, _, uniq⟩ := hs.unique_owner hx
    have e := (uniq p hp hp').trans (uniq q (sub hq) hq').symm
    exact e.symm ▸ hq
  rw [List.perm_iff_count]
  intro p
  simp only [hs.nodup.count, nd.count, eq]

private theorem rows_complete
    (ho : ∀ x ∈ ring, ∀ p ∈ pool, x ∈ cells p → p ∈ ownersFor x)
    (hr : ∀ path p hint, (∀ q ∈ path, compatible rule q p = true) → reject path p hint = false)
    (hs : Covers.Cover cells (fun p q => rule p q = true) ring pool s)
    (sub : path ⊆ s) (nd : path.Nodup)
    (hc : branchCheck ownersFor reject fuel path tr = true) :
    ∃ t ∈ rowsAt ownersFor fuel path tr, s.Perm t := by
  induction fuel generalizing path tr with
  | zero => simp [branchCheck] at hc
  | succ n ih =>
    cases tr with
    | leaf => exact ⟨path, by simp [rowsAt], leaf_perm hs sub nd hc⟩
    | branch x h kids =>
      simp only [branchCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        List.contains_iff_mem, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨hx,hfresh⟩,hskip⟩,hlen⟩,hchild⟩ := hc
      obtain ⟨p, hp, hxp⟩ := hs.covered x hx
      have hout : p ∉ path := by
        intro h
        have ha : sharesCell path x = true :=
          List.any_eq_true.mpr ⟨p,h,List.contains_iff_mem.mpr hxp⟩
        simp [ha] at hfresh
      have good : ∀ q ∈ path, compatible rule q p = true :=
        fun q hq => different_compatible hs (sub hq) hp (fun e => hout (e.symm ▸ hq))
      have chosen := survives (ho x hx p (hs.available p hp) hxp) hskip
        (fun hint => hr path p hint good)
      have hmap := List.map_fst_zip (l₂ := kids) (Nat.le_of_eq hlen)
      rw [← hmap] at chosen
      obtain ⟨⟨p', c⟩, hm, rfl⟩ := List.mem_map.mp chosen
      have sub' : p' :: path ⊆ s := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact hp
        · exact sub h
      obtain ⟨t, ht, e⟩ := ih sub' (List.nodup_cons.mpr ⟨hout,nd⟩) (hchild _ hm)
      rw [rowsAt]
      exact ⟨t, List.mem_flatMap.mpr ⟨_,hm,ht⟩, e⟩

/-- If a certificate passes and the two local tests are conservative, its
leaf count bounds the number of actual output positions. No lower bound
or completeness of a separate witness list is assumed. -/
theorem shell_upper_bound (hd : pool.Nodup)
    (ho : ∀ x ∈ ring, ∀ p ∈ pool, x ∈ cells p → p ∈ ownersFor x)
    (hr : ∀ path p hint, (∀ q ∈ path, compatible rule q p = true) → reject path p hint = false)
    (hc : branchCheck ownersFor reject fuel [] tr = true) :
    (search ring.length rule ring pool).length ≤ leafCount fuel tr := by
  have h : Represents (search ring.length rule ring pool) (rowsAt ownersFor fuel [] tr) := by
    intro s hs
    exact rows_complete ho hr (search_sound hs) (by simp) (by simp) hc
  rw [← rows_length hc]
  exact h.length_le (search_unique _ _ _ hd)

end Chair.Census
