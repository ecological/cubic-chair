import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_11x : fullCounts (block allFrames 44 4) =
    [2,6,8,3] := by decide +kernel
end Chair.Census
