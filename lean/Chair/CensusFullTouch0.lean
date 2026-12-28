import Chair.CensusCore

namespace Chair.Census

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem full_touching_0 : touchCounts (block allFrames 0 12) =
    [50,50,50,50,50,50,50,50,50,50,50,48] := by
  iterate 12
    refine congr (congrArg List.cons ?_) ?_
    · as_aux_lemma => decide +kernel
  rfl

end Chair.Census
