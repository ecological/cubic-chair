import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_3x : fullCounts (block allFrames 12 4) =
    [2,8,8,3] := by decide +kernel
end Chair.Census
