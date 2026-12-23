import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_4x : fullCounts (block allFrames 16 4) =
    [18,4,2,6] := by decide +kernel
end Chair.Census
