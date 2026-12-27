import Chair.FullOwners
import Chair.Witness
import Chair.Unique

/-!
# Proper and improper neighbors under the full rule

The owner certificates already bound which poses can cover each ring
cell. To recover the exact unpruned pool, check that all their entries
occur in the proposed table, and check each table entry against the root.
The two lists have no repetitions, so both counts transfer by permutation.
-/

namespace Chair.Census.Sparse
open Chair.Dissection Chair.Contacts

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

-- Check the table in small blocks to bound kernel memory use.
private theorem b0 : fullBlock0.all fullCandidate = true := by decide +kernel
private theorem b1 : fullBlock1.all fullCandidate = true := by decide +kernel
private theorem b2 : fullBlock2.all fullCandidate = true := by decide +kernel
private theorem b3 : fullBlock3.all fullCandidate = true := by decide +kernel
private theorem b4 : fullBlock4.all fullCandidate = true := by decide +kernel
private theorem b5 : fullBlock5.all fullCandidate = true := by decide +kernel
private theorem b6 : fullBlock6.all fullCandidate = true := by decide +kernel
private theorem b7 : fullBlock7.all fullCandidate = true := by decide +kernel
private theorem b8 : fullBlock8.all fullCandidate = true := by decide +kernel
private theorem b9 : fullBlock9.all fullCandidate = true := by decide +kernel

private theorem candidates : fullPoolData.all fullCandidate = true := by
  simp only [fullPoolData, List.all_flatten, List.all_cons, List.all_nil,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, Bool.and_true]

-- A lookup table avoids a quadratic number of pose comparisons.
-- Each slot stores a nine-bit list index. No correctness property of the
-- encoding is assumed. We check the returned index at every use below.
private def code (p : Pose) : Nat :=
  let axes := 2 * (p.h.x.natAbs - 1) + (if p.h.y.natAbs < p.h.z.natAbs then 0 else 1)
  let signs := (if p.h.x < 0 then 4 else 0) + (if p.h.y < 0 then 2 else 0) +
               (if p.h.z < 0 then 1 else 0)
  let shift := (p.d.x + 2) * 25 + (p.d.y + 2) * 5 + (p.d.z + 2)
  125 * (8 * axes + signs) + shift.toNat

private def positions : Nat :=
  fullPoolData.zipIdx.foldl (fun t pi => t ||| (pi.2 <<< (9 * code pi.1))) 0

private def index (p : Pose) : Nat :=
  (positions >>> (9 * code p)) &&& 511

private theorem nodup : fullPoolData.Nodup := by
  have h : fullPoolData.map index = List.range 307 := by decide +kernel
  have hm : (fullPoolData.map index).Nodup := h.symm ▸ List.nodup_range
  exact (List.pairwise_map.mp hm).imp (fun ne eq => ne (congrArg index eq))

private theorem owners :
    ring.all (fun x => (fullOwnersFor x).all (fun p => fullPoolData[index p]? == some p)) = true := by
  decide +kernel

private theorem table_iff (p : Pose) : p ∈ fullPool ↔ p ∈ fullPoolData := by
  constructor
  · intro hp
    have hn := (touchesRoot_iff p).mpr ((mem_fullPool_iff p).mp hp).2.1
    obtain ⟨x, hx, hm⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hn).2
    have hr := List.contains_iff_mem.mp hm
    have hb := List.all_eq_true.mp owners x hr
    exact List.mem_of_getElem? (eq_of_beq (List.all_eq_true.mp hb p (full_owners x hr p hp hx)))
  · intro hp
    exact fullCandidate_sound (List.all_eq_true.mp candidates p hp)

/-- The sparse table enumerates all full-rule neighbors exactly once. -/
theorem fullPool_perm : fullPool.Perm fullPoolData := by
  apply List.perm_iff_count.mpr
  intro p
  rw [fullPool_nodup.count, nodup.count]
  simp only [table_iff]

/-- The pair count before requiring completion to a shell. -/
theorem fullPool_length : fullPool.length = 307 :=
  fullPool_perm.length_eq.trans (by decide +kernel)

/-- Of the 307 full-rule neighbors, 245 have improper relative frame. -/
theorem fullPool_improper :
    (fullPool.filter (fun p => determinant p.h == -1)).length = 245 :=
  (fullPool_perm.filter (fun p => determinant p.h == -1)).length_eq.trans (by decide +kernel)

end Chair.Census.Sparse
