import Chair.Junctions
import Chair.Extension
import Chair.Existence

/-! # Certified junctions of Appendix A

Grow lists one octant at a time, discarding incompatible pairs immediately.
The comparison with the nine printed words uses their actual proper poses.
-/

namespace Chair.Census.Junction
open Chair.Dissection Chair.Contacts Chair.Rotations
open Chair.Junctions (choices frames nine)

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
set_option Elab.async false

def outward (r : Vec) : Pose := ⟨r, act r ones⟩
def first : Pose := ⟨identity,⟨-1,-1,-1⟩⟩
theorem first_mem : first ∈ K := by decide

def fits (p q : Pose) : Bool :=
  !near p q || (ordinary ++ exceptional).contains (relative p q)

def grow : List Vec → List (List Pose)
  | [] => [[]]
  | d::ds => (choices d).flatMap fun p =>
      ((grow ds).filter (fun ps => ps.all (fits p))).map (p :: ·)

def readWord (w : List Nat) : List Pose :=
  List.zipWith (fun ps i => ps[i]?.getD root) frames w

def stars := nine.map readWord

theorem table : (grow corners).Perm stars := by decide +kernel

def bad (p q : Pose) : Bool :=
  p != q && adjacent p q && exceptional.contains (relative p q)

def directed (s : List Pose) : List (Pose × Pose) :=
  s.flatMap fun p => (s.filter (bad p)).map (p, ·)

def six := stars.filter fun s => !(directed s).isEmpty


theorem choice_spec : ∀ r ∈ rotations, outward r ∈ choices (act r ones) := by
  rw [catalogue_correct.1]
  decide +kernel

theorem choice_data : ∀ d ∈ corners, ∀ p ∈ choices d,
    p.d = d ∧ p.h ∈ rotations ∧ act p.h ones = p.d := by
  decide +kernel

theorem neighbor : ∀ a ∈ corners, ∀ b ∈ corners, a ≠ b →
    ∀ p ∈ choices a, ∀ q ∈ choices b, near p q = true → adjacent p q = true := by
  decide +kernel

theorem star_data : ∀ s ∈ stars,
    s.map Pose.d = corners ∧ s.Nodup ∧
    (∀ p ∈ s, p.h ∈ rotations ∧ act p.h ones = p.d ∧ p.d ∈ cells p) ∧
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      disjoint p q = true ∧ (near p q = true → relative p q ∈ ordinary ++ exceptional)) := by
  decide +kernel

theorem star_separation : ∀ s ∈ stars, ∀ u ∈ stars, (∀ p ∈ s, p ∈ u) → s = u := by
  decide +kernel

theorem seeds : seed ∈ stars ∧ six.length = 6 ∧ six.Nodup := by decide +kernel

/-- Keep the direction from the lexicographically earlier center. -/
def pairs (s : List Pose) : List (Pose × Pose) :=
  (directed s).filter fun (p,q) =>
    p.d.x < q.d.x || (p.d.x == q.d.x &&
      (p.d.y < q.d.y || (p.d.y == q.d.y && p.d.z < q.d.z)))

def endpoints (e : Pose × Pose) : List Pose := [e.1,e.2]

theorem pair_counts : ∀ s ∈ six, s ∈ stars ∧ (pairs s).length = 4 ∧
    ((pairs s).flatMap endpoints).Perm s ∧
    ((pairs s).map (fun e => relative e.1 e.2)).Perm (exceptional ++ exceptional) ∧
    (directed s).Perm ((pairs s) ++ (pairs s).map Prod.swap) := by
  decide +kernel

theorem directed_iff {s : List Pose} {p q : Pose} :
    (p,q) ∈ directed s ↔ p ∈ s ∧ q ∈ s ∧ p ≠ q ∧ adjacent p q = true ∧
      relative p q ∈ exceptional := by
  simp only [directed, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    bad, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem]
  constructor
  · rintro ⟨a,ha,b,⟨hb,⟨⟨ne,h⟩,r⟩⟩,rfl,rfl⟩
    exact ⟨ha,hb,ne,h,r⟩
  · rintro ⟨hp,hq,ne,h,r⟩
    exact ⟨p,hp,q,⟨hq,⟨⟨ne,h⟩,r⟩⟩,rfl,rfl⟩

theorem no_both : ∀ r ∈ ordinary, r ∉ exceptional := by decide +kernel

theorem across_exception : ∀ r ∈ exceptional, ∀ k ∈ K, ∀ l ∈ K,
    near k (inflate r l) = true → relative k (inflate r l) ∈ exceptional →
    k = first ∧ l = first ∧ relative k (inflate r l) = r := by
  decide +kernel

theorem far_data : ∀ r ∈ rotations,
    (act r ones ∈ corners ∧ act r ones ∈ cells (outward r)) ∧
    (∀ e ∈ exceptional, (composePose (outward r) e).d =
      act (composePose (outward r) e).h ones ∧ (composePose (outward r) e).d ≠ act r ones) ∧
    (∀ x ∈ corners, x ≠ act r ones → x ∈ cells ⟨r,zero⟩) ∧
    (∀ v ∈ V, ∃ k ∈ K, k.d = v ∧
      add (act r v) (act (act r k.h) ones) = zero) ∧
    inflate (outward r) first = outward r := by
  rw [catalogue_correct.1]
  decide +kernel

end Chair.Census.Junction
