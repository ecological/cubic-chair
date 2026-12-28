import ChairReal.BallRound8
import ChairReal.BallInitial

namespace Chair.BallTopology.Search
open Chair.Dissection Chair.BallSteps Chair.Census Chair.Contacts
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

/-- Every directed placement covering a demand belongs to this 30-element list. -/
theorem live30_valid : Valid live30 :=
  end_elimination stage8 (by decide +kernel) initial_choices

end Chair.BallTopology.Search
