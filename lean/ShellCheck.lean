import Chair.Reroot

/-!
# Executable cross-check of the finite enumeration in Lemma 1

Run with `lake exe shellcheck`. These checks run as a program. They supply
no axiom, theorem or input data to any proof module.
-/

open Chair.Census Chair.Dissection Chair.Panels Chair.Contacts

private def checkCount (label : String) (actual expected : Nat) : IO Unit := do
  IO.println s!"{label}    {actual}"
  unless actual == expected do
    throw <| IO.userError s!"{label} expected {expected}, got {actual}"

private def signatureOf (s : List Pose) : Nat × Nat × Nat :=
  ((s.filter fun p => (normals.map twice).contains p.d).length,
   (s.filter fun p => corners.contains p.d).length,
   (s.filter fun p => V.contains (cell p ones)).length)

def main : IO Unit := do
  let f := fullShells
  let a := used f
  checkCount "Full shells" f.length 154
  checkCount "Full poses" a.length 34
  checkCount "Improper matching pairs" (fullPool.filter fun p => determinant p.h == -1).length 245
  checkCount "Improper poses in full shells" (a.filter fun p => determinant p.h != 1).length 0
  let b := binaryShells
  checkCount "Binary shells" b.length 197
  checkCount "Binary poses" (used b).length 53
  let keep := retained b
  checkCount "Retained shells" keep.length 145
  checkCount "Retained poses" (used keep).length 33
  checkCount "Outer I" (keep.filter fun s => signatureOf s == (6,1,0)).length 128
  checkCount "Outer II" (keep.filter fun s => signatureOf s == (6,2,1)).length 16
  let cores := keep.filter fun s => signatureOf s == (0,8,7)
  checkCount "Core" cores.length 1
  for s in keep do
    let ds := s.map Pose.d
    unless ds.eraseDups.length == ds.length &&
        ds.all (fun d => corners.contains d || (normals.map twice).contains d) do
      throw <| IO.userError "Unexpected displacement"
  for s in cores do
    let holes := s.filter fun p => V.contains (cell p ones)
    unless decide (holes.Perm (K.erase root)) do
      throw <| IO.userError "Unexpected core partners"
  IO.println "All shell cross-checks passed."
