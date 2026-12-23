import Chair.CensusCore
namespace Chair.Census
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_pool_0x : fullCounts (block allFrames 0 4) =
    [4,10,6,2] := by decide +kernel
end Chair.Census
