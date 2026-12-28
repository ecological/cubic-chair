import Chair.CensusCore
namespace Chair.Census
open Chair.Rotations
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem binary_pool_3x : binaryCounts (block rotations 12 4) =
    [22,30,23,23] := by
  iterate 4
    refine congr (congrArg List.cons ?_) ?_
    · as_aux_lemma => decide +kernel
  rfl
end Chair.Census
