import Chair.CensusCore

namespace Chair.Census

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_touching_0 : touchCounts (block allFrames 0 12) =
    [50,50,50,50,50,50,50,50,50,50,50,48] := by
  decide +kernel

end Chair.Census
