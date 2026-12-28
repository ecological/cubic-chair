import Chair.TheoremD
import Chair.Frequencies

/-!
# The 81 parent shells and the geometric substitution of Appendix C

Names encode lists of directed relative poses. Their order is immaterial.
Every table entry is tested against the actual face contacts in the patch
of children. The additional symbol `none` denotes H.
-/

namespace Chair.Census.Shells
open Chair.Dissection Chair.Contacts Chair.Rotations Chair.Frequencies Chair.Frequencies.Shell

def ax := exceptional[0]
def ay := exceptional[1]
def alphabet := ordinary ++ exceptional

def inputs := (retained Examples.binary).filter fun s => s.all alphabet.contains

def names : List Shell := [Z,A₀,B₀,A 0,A 1,A 2,A 3,A 4,A 5,B 0,B 1,B 2,B 3,B 4,B 5,X,Y]
def symbols : List (Option Shell) := none :: names.map some

private def decode (l : List Nat) := l.map fun i => alphabet[i]?.getD root

def pattern : Option Shell → List Pose
  | some Z => decode [2,8,11,14,16,17,21,27]
  | some A₀ => decode [3,6,15,17,20,22,23]
  | some (A i) => decode ([
    [6,13,20,22,23,24,25],[6,13,18,19,20,22,25],[4,5,6,13,20,22,25],
    [6,13,20,22,25,28,29],[0,1,6,13,20,22,25],[6,10,12,13,20,22,25]][i.val])
  | some B₀ => decode [3,7,9,15,16,17,23,26]
  | some (B i) => decode ([
    [7,9,13,16,23,24,25,26],[7,9,13,16,18,19,25,26],[4,5,7,9,13,16,25,26],
    [7,9,13,16,25,26,28,29],[0,1,7,9,13,16,25,26],[7,9,10,12,13,16,25,26]][i.val])
  | some X => decode [3,15,17,20,22,23,30]
  | some Y => decode [3,6,15,17,22,23,31]
  | none => decode [3,15,17,22,23,30,31]

def row (s : List Pose) : Option Shell :=
  if s.contains ax then (if s.contains ay then none else some X)
  else if s.contains ay then some Y
  else if (shellSignature s).2.1 = 8 then some Z
  else if (shellSignature s).2.1 = 2 then some B₀ else some A₀

def nextRow : Option Shell → List (Option Shell)
  | some n => (children n).map some
  | none => [none,some (A 0),some (A 1),some (A 2),some (A 3),some (A 4),some (A 5),some Z]

def seam (k r : Pose) : List Pose :=
  ((K.map (inflate r)).filter fun l => k != l && near k l && adjacent k l).map (relative k)

def output (s : List Pose) (k : Pose) : List Pose := (root :: s).flatMap (seam k)

set_option maxRecDepth 100000
set_option maxHeartbeats 120000000
set_option Elab.async false

theorem names_complete (n : Shell) : n ∈ names := by
  cases n <;> decide +revert +kernel

theorem sizes : inputs.length = 81 ∧ symbols.length = 18 ∧ symbols.Nodup ∧
    names.length = 17 ∧ names.Nodup ∧ (used inputs).Perm alphabet := by decide +kernel

theorem row_counts : ([some A₀,some B₀,some Z,some X,some Y,none].map
    (fun r => (inputs.map row).count r)) = [16,16,1,16,16,16] := by decide +kernel

theorem named : ∀ n ∈ symbols, (∃ s ∈ inputs, s.Perm (pattern n)) ∧
    nextRow (row (pattern n)) = nextRow n ∧
    (ax ∈ pattern n ↔ n = some X ∨ n = none) ∧
    (ay ∈ pattern n ↔ n = some Y ∨ n = none) ∧
    (∀ m ∈ symbols, (pattern n).all (pattern m).contains = true → n = m) := by
  decide +kernel

theorem transitions : ∀ s ∈ inputs, ∀ i : Fin 8,
    (output s K[i.val]).Perm (pattern ((nextRow (row s))[i.val]?.join)) := by
  decide +kernel

end Chair.Census.Shells
