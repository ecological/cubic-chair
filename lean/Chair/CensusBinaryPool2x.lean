import Chair.CensusCore
namespace Chair.Census
open Chair.Rotations
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem binary_pool_2x : binaryCounts (block rotations 8 4) =
    [26,22,28,20] := by decide +kernel
end Chair.Census
