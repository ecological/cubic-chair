import Chair.CensusFullTouch0
import Chair.CensusFullTouch1
import Chair.CensusFullTouch2
import Chair.CensusFullTouch3
import Chair.CensusFullPool0x
import Chair.CensusFullPool1x
import Chair.CensusFullPool2x
import Chair.CensusFullPool3x
import Chair.CensusFullPool4x
import Chair.CensusFullPool5x
import Chair.CensusFullPool6x
import Chair.CensusFullPool7x
import Chair.CensusFullPool8x
import Chair.CensusFullPool9x
import Chair.CensusFullPool10x
import Chair.CensusFullPool11x
import Chair.CensusBinaryTouch0
import Chair.CensusBinaryTouch1
import Chair.CensusBinaryPool0x
import Chair.CensusBinaryPool1x
import Chair.CensusBinaryPool2x
import Chair.CensusBinaryPool3x
import Chair.CensusBinaryPool4x
import Chair.CensusBinaryPool5x

/-!
# Generated placement counts for Lemma 1

Each imported module checks twelve touching frames or four matching frames.
The proof splits the list equality one entry at a time. Each head is checked by
a separate kernel computation, so the kernel can release its intermediate terms
before checking the next frame. The final theorem recombines the counts.
The separate proofs of the search and its counts are in Pivot, Unique and LemmaOne.
-/

namespace Chair.Census
open Chair.Rotations

theorem frame_counts : allFrames.length = 48 ∧ rotations.length = 24 ∧ ring.length = 22 := by
  decide +kernel

private theorem touch_sum {fs : List Chair.Dissection.Vec} {ns : List Nat}
    (h : touchCounts fs = ns) :
    (fs.map fun r => (touchingFor r).length).sum = ns.sum :=
  congrArg List.sum h

private theorem full_sum {fs : List Chair.Dissection.Vec} {ns : List Nat}
    (h : fullCounts fs = ns) :
    (fs.map fun r => (fullFor r).length).sum = ns.sum :=
  congrArg List.sum h

private theorem binary_sum {fs : List Chair.Dissection.Vec} {ns : List Nat}
    (h : binaryCounts fs = ns) :
    (fs.map fun r => (binaryFor r).length).sum = ns.sum :=
  congrArg List.sum h

theorem full_touching_count : fullTouching.length = 2388 := by
  have hall : allFrames =
      block allFrames 0 12 ++ block allFrames 12 12 ++
      block allFrames 24 12 ++ block allFrames 36 12 := by
    decide +kernel
  unfold fullTouching
  rw [hall]
  simp only [List.flatMap_append, List.length_append, List.length_flatMap]
  rw [touch_sum full_touching_0, touch_sum full_touching_1,
    touch_sum full_touching_2, touch_sum full_touching_3]
  decide +kernel

theorem full_pool_count : fullPool.length = 307 := by
  have hall4 : allFrames =
      block allFrames 0 4 ++ block allFrames 4 4 ++
      block allFrames 8 4 ++ block allFrames 12 4 ++
      block allFrames 16 4 ++ block allFrames 20 4 ++
      block allFrames 24 4 ++ block allFrames 28 4 ++
      block allFrames 32 4 ++ block allFrames 36 4 ++
      block allFrames 40 4 ++ block allFrames 44 4 := by
    decide +kernel
  unfold fullPool
  rw [hall4]
  simp only [List.flatMap_append, List.length_append, List.length_flatMap]
  rw [full_sum full_pool_0x, full_sum full_pool_1x,
    full_sum full_pool_2x, full_sum full_pool_3x,
    full_sum full_pool_4x, full_sum full_pool_5x,
    full_sum full_pool_6x, full_sum full_pool_7x,
    full_sum full_pool_8x, full_sum full_pool_9x,
    full_sum full_pool_10x, full_sum full_pool_11x]
  decide +kernel

theorem binary_touching_count : binaryTouching.length = 1194 := by
  have hrot : rotations = block rotations 0 12 ++ block rotations 12 12 := by
    decide +kernel
  unfold binaryTouching
  rw [hrot]
  simp only [List.flatMap_append, List.length_append, List.length_flatMap]
  rw [touch_sum binary_touching_0, touch_sum binary_touching_1]
  decide +kernel

theorem binary_pool_count : binaryPool.length = 572 := by
  have hrot4 : rotations =
      block rotations 0 4 ++ block rotations 4 4 ++ block rotations 8 4 ++
      block rotations 12 4 ++ block rotations 16 4 ++ block rotations 20 4 := by
    decide +kernel
  unfold binaryPool
  rw [hrot4]
  simp only [List.flatMap_append, List.length_append, List.length_flatMap]
  rw [binary_sum binary_pool_0x, binary_sum binary_pool_1x,
    binary_sum binary_pool_2x, binary_sum binary_pool_3x,
    binary_sum binary_pool_4x, binary_sum binary_pool_5x]
  decide +kernel

theorem candidate_counts :
    fullTouching.length = 2388 ∧ fullPool.length = 307 ∧
    binaryTouching.length = 1194 ∧ binaryPool.length = 572 :=
  ⟨full_touching_count, full_pool_count, binary_touching_count, binary_pool_count⟩

end Chair.Census
