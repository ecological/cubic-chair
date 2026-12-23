import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_2x : fullCounts (block allFrames 8 4) =
    [6,2,4,21] := by decide +kernel
end Chair.Census
