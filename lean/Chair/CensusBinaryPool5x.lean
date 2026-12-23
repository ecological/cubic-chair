import Chair.CensusCore
namespace Chair.Census
open Chair.Rotations
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem binary_pool_5x : binaryCounts (block rotations 20 4) =
    [20,23,23,24] := by decide +kernel
end Chair.Census
