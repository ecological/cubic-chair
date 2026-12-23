import Chair.CensusCore
namespace Chair.Census
open Chair.Rotations
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem binary_touching_0 : touchCounts (block rotations 0 12) =
    [50,50,50,50,50,50,50,48,50,50,50,50] := by decide +kernel
end Chair.Census
