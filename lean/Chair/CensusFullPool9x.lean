import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_9x : fullCounts (block allFrames 36 4) =
    [18,2,2,8] := by decide +kernel
end Chair.Census
