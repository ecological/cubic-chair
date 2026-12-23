import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_10x : fullCounts (block allFrames 40 4) =
    [8,2,3,19] := by decide +kernel
end Chair.Census
