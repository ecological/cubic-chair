import Chair.CensusCore
namespace Chair.Census
open Chair.Rotations
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem binary_pool_0x : binaryCounts (block rotations 0 4) =
    [30,22,23,23] := by decide +kernel
end Chair.Census
