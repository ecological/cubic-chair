import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_6x : fullCounts (block allFrames 24 4) =
    [2,6,10,4] := by decide +kernel
end Chair.Census
