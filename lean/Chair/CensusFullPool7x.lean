import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_7x : fullCounts (block allFrames 28 4) =
    [6,3,3,19] := by decide +kernel
end Chair.Census
