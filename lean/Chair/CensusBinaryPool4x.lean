import Chair.CensusCore
namespace Chair.Census
open Chair.Rotations
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem binary_pool_4x : binaryCounts (block rotations 16 4) =
    [28,23,23,22] := by decide +kernel
end Chair.Census
