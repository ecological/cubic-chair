import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_1x : fullCounts (block allFrames 4 4) =
    [18,2,2,6] := by decide +kernel
end Chair.Census
