import Chair.ExampleStats
import Chair.Witness

/-!
# Certified lower-bound witnesses for Lemma 1

Check all the proposed shells against the geometry and both directions
of each matching test. The search specification converts each accepted
shell to an actual output, up to the order in which its poses are listed.
Distinctness is checked separately in ExampleStats.
-/

namespace Chair.Census.Examples

-- Bound peak memory by reducing one table at a time.
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

private theorem full_accepted : full.all fullWitness = true := by
  decide +kernel

private theorem binary_accepted : binary.all binaryWitness = true := by
  decide +kernel

theorem full_valid : Represents full fullShells := by
  intro s hs
  exact fullShells_spec.mp (fullWitness_sound (List.all_eq_true.mp full_accepted s hs))

theorem binary_valid : Represents binary binaryShells := by
  intro s hs
  exact binaryShells_spec.mp (binaryWitness_sound (List.all_eq_true.mp binary_accepted s hs))

end Chair.Census.Examples
