import Chair.BallTest

/-! Run the finite test as a numerical cross-check. Its result is never
used as a proof or as a hypothesis in the audited declarations. -/
open Chair.BallTopology.Search Chair.Dissection

private def report (s : String) (n expected : Nat) : IO Unit := do
  IO.println s!"{s}    {n}"
  (← IO.getStdout).flush
  unless n == expected do
    throw (IO.userError s!"Expected {expected} for {s}, got {n}")

private def runSearch (a : List Pose) : IO Unit := do
  report "Initial directed poses" a.length 645
  let b := narrow a
  report "First pass" b.length 163
  let c := narrow b
  report "Second pass" c.length 67
  let d := narrow c
  report "Third pass" d.length 31
  report "Root covers" (complete d [Chair.Contacts.root]).length 225
  report "Root neighborhoods" (stars d).length 21
  unless test d do
    throw (IO.userError "The ring test failed")
  IO.println "All root neighborhoods pass the ring test."

def main : IO Unit := runSearch initial
