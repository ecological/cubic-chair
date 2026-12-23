import Chair.Dissection

/-!
# The rotation obstruction in §13

Work in units of D, with integer lifts of all node offsets. The hypotheses
are exposed at the end in no_symmetry. In particular the return of the origin
is an exact integer equality, not merely equality modulo q.
-/

namespace Chair.Rotations
open Chair.Dissection

def zero : Vec := ⟨0, 0, 0⟩
def identity : Vec := ⟨1, 2, 3⟩
def dot (w v : Vec) : Int := w.x*v.x + w.y*v.y + w.z*v.z

/-- Choose the representative whose first nonzero coordinate is positive. -/
def axes : List Vec := [
  ⟨1,0,0⟩, ⟨0,1,0⟩, ⟨0,0,1⟩,
  ⟨1,1,0⟩, ⟨1,-1,0⟩, ⟨1,0,1⟩, ⟨1,0,-1⟩, ⟨0,1,1⟩, ⟨0,1,-1⟩,
  ⟨1,1,1⟩, ⟨1,1,-1⟩, ⟨1,-1,1⟩, ⟨1,-1,-1⟩]

def ternary : List Vec :=
  let t : List Int := [-1,0,1]
  t.flatMap fun a => t.flatMap fun b => t.map fun c => ⟨a,b,c⟩

theorem axes_complete : axes.length = 13 ∧ axes.Nodup ∧
    (axes ++ axes.map (sub zero)).Perm (ternary.erase zero) := by
  decide +kernel

/-- Scan every triple of signed row indices. A determinant of 1 rules out
repeated unsigned coordinates and all orientation reversing permutations. -/
def rows : List Vec :=
  let t : List Int := [1,-1,2,-2,3,-3]
  t.flatMap fun a => t.flatMap fun b => t.map fun c => ⟨a,b,c⟩

def rotations := rows.filter (fun r => determinant r == 1)

def Multiple (q : Int) (v : Vec) : Prop := q ∣ v.x ∧ q ∣ v.y ∧ q ∣ v.z

/-- If q is odd, doubling a residue cannot kill a nonzero difference. -/
private theorem cancel_two {q x : Int} (odd : ∃ k, q = 2*k+1)
    (h : q ∣ x+x) : q ∣ x := by
  obtain ⟨k, hk⟩ := odd
  obtain ⟨u, hu⟩ := h
  refine ⟨x-k*u, ?_⟩
  grind

private theorem sign_test {q x t : Int} (odd : ∃ k, q = 2*k+1)
    (h : q ∣ t) (e : t = x ∨ t = -x ∨ t = x+x ∨ t = -(x+x)) : q ∣ x := by
  rcases e with rfl | rfl | rfl | rfl
  · exact h
  · exact Int.dvd_neg.mp h
  · exact cancel_two odd h
  · exact cancel_two odd (Int.dvd_neg.mp h)

private def catalogue : List Vec := [
  ⟨1,2,3⟩, ⟨1,-2,-3⟩, ⟨1,3,-2⟩, ⟨1,-3,2⟩,
  ⟨-1,2,-3⟩, ⟨-1,-2,3⟩, ⟨-1,3,2⟩, ⟨-1,-3,-2⟩,
  ⟨2,1,-3⟩, ⟨2,-1,3⟩, ⟨2,3,1⟩, ⟨2,-3,-1⟩,
  ⟨-2,1,3⟩, ⟨-2,-1,-3⟩, ⟨-2,3,-1⟩, ⟨-2,-3,1⟩,
  ⟨3,1,2⟩, ⟨3,-1,-2⟩, ⟨3,2,-1⟩, ⟨3,-2,1⟩,
  ⟨-3,1,-2⟩, ⟨-3,-1,2⟩, ⟨-3,2,1⟩, ⟨-3,-2,-1⟩]

set_option maxHeartbeats 2000000 in
theorem catalogue_correct : rotations = catalogue ∧ rotations.length = 24 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
/-- A nonidentity rotation has a fixed projection. If it fixes a difference
modulo q, some (possibly other) projection of that difference is zero.
The first nontrivial row gives the second witness. -/
theorem rotation_witness {r : Vec} (hr : r ∈ rotations) (hne : r ≠ identity) :
    (∃ w ∈ axes, ∀ x, dot w (act r x) = dot w x) ∧
    (∀ q : Int, (∃ k, q = 2*k+1) → ∀ x, Multiple q (sub (act r x) x) →
        ∃ v ∈ axes, q ∣ dot v x) := by
  rw [catalogue_correct.1] at hr
  simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact (hne rfl).elim
  · refine ⟨⟨⟨1,0,0⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨0,1,0⟩, by decide, sign_test odd hm.2.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,0,0⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨0,1,-1⟩, by decide, sign_test odd hm.2.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,0,0⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨0,1,1⟩, by decide, sign_test odd hm.2.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨0,1,0⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨0,0,1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨0,1,1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨0,1,-1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,1,0⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,-1,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨0,0,1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,-1,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,1,1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,-1,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,1,-1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,-1,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨0,0,1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,1,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,-1,0⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,1,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,-1,-1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,1,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,-1,1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,1,0⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,1,1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,-1⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,-1,1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,-1⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨0,1,0⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,-1⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,0,1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,-1⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,1,-1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,1⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,-1,-1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,1⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨0,1,0⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,1⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega
  · refine ⟨⟨⟨1,0,-1⟩, by decide, ?_⟩, ?_⟩
    · intro x
      simp [dot, act, coord] <;> omega
    · intro q odd x hm
      refine ⟨⟨1,0,1⟩, by decide, sign_test odd hm.1 ?_⟩
      simp [dot, sub, act, coord] <;> omega

def move (r s x : Vec) : Vec := add (act r x) s

def orbit (r s : Vec) : Nat → Vec
  | 0 => zero
  | n+1 => move r s (orbit r s n)

theorem no_drift {r s w : Vec} (axis : ∀ x, dot w (act r x) = dot w x)
    (returns : ∃ n : Nat, 0 < n ∧ orbit r s n = zero) : dot w s = 0 := by
  have drift : ∀ n : Nat, dot w (orbit r s n) = (n : Int) * dot w s := by
    intro n
    induction n with
    | zero => simp [orbit, zero, dot]
    | succ n ih =>
      have lin : ∀ a b : Vec, dot w (add a b) = dot w a + dot w b := by
        intro a b
        simp only [dot, add, Int.mul_add]
        omega
      rw [orbit, move, lin, axis, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
  obtain ⟨n,hn,he⟩ := returns
  have h := (drift n).symm
  rw [he, show dot w zero = 0 by simp [dot, zero]] at h
  exact (Int.mul_eq_zero.mp h).resolve_left (by omega)

/-- S is intended to contain all integer lifts of the chosen offsets.
Two members agreeing under any one of the 13 projections agree modulo q. -/
def Separates (q : Int) (S : Vec → Prop) : Prop :=
  ∀ x y, S x → S y → ∀ w ∈ axes, q ∣ dot w x - dot w y → Multiple q (sub x y)

private theorem act_zero (r : Vec) : act r zero = zero := by
  simp [act, coord, zero]

private theorem difference {q : Int} {r s x : Vec}
    (hx : Multiple q (sub (move r s x) x))
    (hz : Multiple q (sub (move r s zero) zero)) :
    Multiple q (sub (act r x) x) := by
  unfold move at hx hz
  rw [act_zero] at hz
  simp only [Multiple, add, sub, zero, Int.zero_add, Int.sub_zero] at hx hz ⊢
  have subtr : ∀ a b c : Int, q ∣ a + b - c → q ∣ b → q ∣ a - c := by
    intro a b c h hb
    rw [show a - c = a + b - c - b by omega]
    exact Int.dvd_sub h hb
  exact ⟨subtr _ _ _ hx.1 hz.1, subtr _ _ _ hx.2.1 hz.2.1, subtr _ _ _ hx.2.2 hz.2.2⟩

/-- The final obstruction of Theorem A. Inputs still owed by the geometry:
a common frame, a proper signed permutation, a collection of offsets with
injective projections containing at least two residues including zero,
preservation of its integer lifts, and a positive iterate taking the origin
back exactly (from absence of translation periods). No bound is put on q. -/
theorem no_symmetry {q : Int} {S : Vec → Prop} {r s : Vec}
    (odd : ∃ k, q = 2*k+1) (proper : r ∈ rotations)
    (sep : Separates q S) (base : S zero)
    (other : ∃ x, S x ∧ ¬ Multiple q x)
    (preserves : ∀ x, S x → S (move r s x))
    (returns : ∃ n : Nat, 0 < n ∧ orbit r s n = zero) :
    r = identity ∧ s = zero := by
  have hr : r = identity := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨⟨w,hw,ha⟩, test⟩ := rotation_witness proper hne
    have hs := no_drift ha returns
    have fixed : ∀ x, S x → Multiple q (sub (move r s x) x) := by
      intro x hx
      apply sep _ _ (preserves x hx) hx w hw
      have lin : dot w (move r s x) = dot w (act r x) + dot w s := by
        simp only [dot, move, add, Int.mul_add]
        omega
      rw [lin, ha, hs, Int.add_zero, Int.sub_self]
      exact Int.dvd_zero _
    obtain ⟨x,hx,hne'⟩ := other
    obtain ⟨v,hv,eq⟩ := test q odd x (difference (fixed x hx) (fixed zero base))
    have hzero : dot v zero = 0 := by simp [dot, zero]
    have hsub : sub x zero = x := by simp [sub, zero]
    apply hne'
    rw [← hsub]
    apply sep _ _ hx base v hv
    rwa [hzero, Int.sub_zero]
  subst r
  refine ⟨rfl, ?_⟩
  have all : ∀ w, dot w s = 0 := by
    intro w
    apply no_drift _ returns
    intro x
    simp [act, coord, identity]
  have h1 := all ⟨1,0,0⟩
  have h2 := all ⟨0,1,0⟩
  have h3 := all ⟨0,0,1⟩
  simp [dot] at h1 h2 h3
  cases s
  simp_all [zero]

def steps (r s : Vec) : Nat → Vec → Vec
  | 0, x => x
  | n+1, x => move r s (steps r s n x)

theorem steps_zero (r s : Vec) (n : Nat) : steps r s n zero = orbit r s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [steps, ih, orbit]

set_option maxHeartbeats 4000000 in
/-- Every proper signed permutation has order 1, 2, 3 or 4. Any affine
map with this linear part has a pure translation as a positive power. -/
theorem power_translation (r s : Vec) (proper : r ∈ rotations) :
    ∃ n : Nat, 0 < n ∧ n ≤ 4 ∧ ∀ x, steps r s n x = add x (steps r s n zero) := by
  rw [catalogue_correct.1] at proper
  simp only [catalogue, List.mem_cons, List.not_mem_nil, or_false] at proper
  rcases proper with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · refine ⟨1, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨2, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨4, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨4, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨2, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨2, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨2, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨2, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨2, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨4, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨3, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨3, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨4, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨2, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨3, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨3, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨3, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨3, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨4, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨2, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨3, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨3, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨4, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega
  · refine ⟨2, by decide, by decide, ?_⟩
    intro x
    simp [steps, move, add, act, coord, zero] <;> omega

/-- A translation occurring as a power of this candidate symmetry must
vanish. This follows if the whole tiling has no nonzero translation. -/
def NoTranslationPower (r s : Vec) : Prop :=
  ∀ (n : Nat) (t : Vec), 0 < n → (∀ x, steps r s n x = add x t) → t = zero

/-- The algebraic conclusion of §13, directly from exclusion of translations.
No assumption of a fixed point or a bound on the symmetry order is required. -/
theorem obstruction {q : Int} {S : Vec → Prop} {r s : Vec}
    (odd : ∃ k, q = 2*k+1) (proper : r ∈ rotations)
    (sep : Separates q S) (base : S zero)
    (other : ∃ x, S x ∧ ¬ Multiple q x)
    (preserves : ∀ x, S x → S (move r s x))
    (aperiodic : NoTranslationPower r s) :
    r = identity ∧ s = zero := by
  apply no_symmetry odd proper sep base other preserves
  obtain ⟨n,hn,_,power⟩ := power_translation r s proper
  exact ⟨n,hn,(steps_zero r s n).symm.trans (aperiodic n _ hn power)⟩

end Chair.Rotations
