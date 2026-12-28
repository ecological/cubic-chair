import ChairReal.BallRound7

/-! Round 8. Check 5 forbidden pairs and filter the seven demand lists. -/

namespace Chair.BallTopology.Search
open Chair.Dissection Chair.BallSteps Chair.Census Chair.Contacts
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private def batch8_0 : Batch :=
  [⟨⟨⟨-3,-2,1⟩,⟨-2,-2,-4⟩⟩,⟨⟨11,[5593,2013,5581,0,5573]⟩,[⟨9,[2445,2461,2449,11609]⟩]⟩⟩,
   ⟨⟨⟨-2,1,3⟩,⟨-3,-2,-3⟩⟩,⟨⟨10,[385,249,321,373,3565,265,389]⟩,[]⟩⟩,
   ⟨⟨⟨-1,-2,-3⟩,⟨-2,-2,-4⟩⟩,⟨⟨9,[6473,0,0,0]⟩,[⟨0,[5814,938,1978,26,11654,3966]⟩,⟨5,[110,190,182,42,10,114,30,3994]⟩,⟨15,[8934,10853,10925]⟩]⟩⟩,
   ⟨⟨⟨-1,-2,-3⟩,⟨3,-2,-3⟩⟩,⟨⟨11,[8505,0,8493,0,8485]⟩,[⟨7,[12213,12257,12153,12245,12153,12197]⟩,⟨17,[11161,11145,11025,11133,3565,11021,10989]⟩]⟩⟩,
   ⟨⟨⟨3,2,1⟩,⟨-1,-2,-3⟩⟩,⟨⟨2,[8490,10310,0,0]⟩,[⟨20,[10061,10117,12329,10201,12485]⟩,⟨8,[11847,5793,5809]⟩]⟩⟩]

private theorem batch8_0_ok : runBatch dead7 options7 batch8_0 = true := by decide +kernel

def dead8 : List Pose :=
  batch8_0.map Prod.fst ++ dead7

private theorem blocked8 : Offers choices → Dead dead8 :=
  combine_dead (batch_ok stage7 batch8_0_ok)
  (fun init => (stage7 init).1)

def options8 (d : Cell) : List Pose :=
  if d = ⟨0,1,0⟩ then
    [⟨⟨1,2,3⟩,⟨-2,-2,-2⟩⟩,⟨⟨2,1,-3⟩,⟨0,0,-4⟩⟩] else
  if d = ⟨0,3,1⟩ then
    [⟨⟨1,-3,2⟩,⟨-2,2,-2⟩⟩,⟨⟨1,-3,2⟩,⟨0,4,0⟩⟩,⟨⟨3,-2,1⟩,⟨0,4,0⟩⟩] else
  if d = ⟨0,3,2⟩ then
    [⟨⟨-2,1,3⟩,⟨-4,0,0⟩⟩,⟨⟨-1,3,2⟩,⟨-4,0,0⟩⟩,⟨⟨3,-1,-2⟩,⟨-4,0,0⟩⟩,
     ⟨⟨3,-1,-2⟩,⟨-2,2,2⟩⟩] else
  if d = ⟨1,0,3⟩ then
    [⟨⟨-3,-1,2⟩,⟨0,0,4⟩⟩,⟨⟨-2,-3,1⟩,⟨0,0,4⟩⟩,⟨⟨-1,-2,3⟩,⟨0,0,4⟩⟩,
     ⟨⟨1,3,-2⟩,⟨0,0,4⟩⟩,⟨⟨2,1,-3⟩,⟨-2,-2,2⟩⟩,⟨⟨2,1,-3⟩,⟨0,0,4⟩⟩,
     ⟨⟨3,2,-1⟩,⟨0,0,4⟩⟩] else
  if d = ⟨2,0,3⟩ then
    [⟨⟨-2,3,-1⟩,⟨0,-4,0⟩⟩,⟨⟨-2,3,-1⟩,⟨2,-2,2⟩⟩,⟨⟨2,-1,3⟩,⟨0,-4,0⟩⟩,
     ⟨⟨3,-2,1⟩,⟨0,-4,0⟩⟩] else
  if d = ⟨2,2,2⟩ then
    [⟨⟨-3,-1,2⟩,⟨2,2,2⟩⟩,⟨⟨-2,-3,1⟩,⟨2,2,2⟩⟩,⟨⟨-1,-2,3⟩,⟨2,2,2⟩⟩,
     ⟨⟨1,2,3⟩,⟨2,2,2⟩⟩,⟨⟨1,3,-2⟩,⟨2,2,2⟩⟩,⟨⟨2,1,-3⟩,⟨2,2,2⟩⟩,
     ⟨⟨3,2,-1⟩,⟨2,2,2⟩⟩] else
  if d = ⟨3,1,0⟩ then
    [⟨⟨-3,2,1⟩,⟨2,-2,-2⟩⟩,⟨⟨-3,2,1⟩,⟨4,0,0⟩⟩,⟨⟨-1,3,2⟩,⟨4,0,0⟩⟩] else
  []

private def trim8 (d : Cell) : List Nat :=
  if d = ⟨0,1,0⟩ then
    [12545,12553,12561,0,0,12577] else
  if d = ⟨0,3,1⟩ then
    [0,0,0] else
  if d = ⟨0,3,2⟩ then
    [0,0,0,0] else
  if d = ⟨1,0,3⟩ then
    [0,0,0,0,0,0,0] else
  if d = ⟨2,0,3⟩ then
    [0,0,0,12557,0] else
  if d = ⟨2,2,2⟩ then
    [0,0,0,0,0,0,0,12581] else
  if d = ⟨3,1,0⟩ then
    [0,0,12569,0,12549] else
  []

private theorem lists8 : checkLists dead8 options7 options8 trim8 = true := by decide +kernel

theorem stage8 : Eliminated dead8 options8 :=
  shorten stage7 blocked8 trim8 lists8

end Chair.BallTopology.Search
