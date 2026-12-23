import Chair.CensusCore
namespace Chair.Census
open Chair.Rotations
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem binary_pool_1x : binaryCounts (block rotations 4 4) =
    [22,26,22,24] := by decide +kernel
end Chair.Census
