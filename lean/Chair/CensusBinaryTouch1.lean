import Chair.CensusCore
namespace Chair.Census
open Chair.Rotations
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem binary_touching_1 : touchCounts (block rotations 12 12) =
    [50,48,50,50,50,50,50,50,50,50,50,48] := by decide +kernel
end Chair.Census
