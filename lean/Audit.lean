import Chair

/- Public proof dependencies of this snapshot. -/

#print axioms Chair.BallSteps.ball_reduction

#print axioms Chair.Census.full_touching_0
#print axioms Chair.Census.full_touching_1
#print axioms Chair.Census.full_touching_2
#print axioms Chair.Census.full_touching_3
#print axioms Chair.Census.full_pool_0x
#print axioms Chair.Census.full_pool_1x
#print axioms Chair.Census.full_pool_2x
#print axioms Chair.Census.full_pool_3x
#print axioms Chair.Census.full_pool_4x
#print axioms Chair.Census.full_pool_5x
#print axioms Chair.Census.full_pool_6x
#print axioms Chair.Census.full_pool_7x
#print axioms Chair.Census.full_pool_8x
#print axioms Chair.Census.full_pool_9x
#print axioms Chair.Census.full_pool_10x
#print axioms Chair.Census.full_pool_11x
#print axioms Chair.Census.binary_touching_0
#print axioms Chair.Census.binary_touching_1
#print axioms Chair.Census.binary_pool_0x
#print axioms Chair.Census.binary_pool_1x
#print axioms Chair.Census.binary_pool_2x
#print axioms Chair.Census.binary_pool_3x
#print axioms Chair.Census.binary_pool_4x
#print axioms Chair.Census.binary_pool_5x
#print axioms Chair.Census.frame_counts
#print axioms Chair.Census.full_touching_count
#print axioms Chair.Census.full_pool_count
#print axioms Chair.Census.binary_touching_count
#print axioms Chair.Census.binary_pool_count
#print axioms Chair.Census.candidate_counts

#print axioms Chair.Contacts.panel_data
#print axioms Chair.Contacts.ordinary_check
#print axioms Chair.Contacts.exception_check

#print axioms Chair.Covers.compatible_symm
#print axioms Chair.Covers.Cover.perm
#print axioms Chair.Covers.Cover.reorder
#print axioms Chair.Covers.Cover.nodup
#print axioms Chair.Covers.Cover.unique_owner
#print axioms Chair.Covers.branch_iff
#print axioms Chair.Covers.search_sound
#print axioms Chair.Covers.search_complete
#print axioms Chair.Covers.search_spec
#print axioms Chair.Covers.search_empty_iff
#print axioms Chair.Covers.filtered_empty_iff

#print axioms Chair.Descent.vanishes_of_descent
#print axioms Chair.Descent.no_period_of_hierarchy
#print axioms Chair.Descent.OneColor.unique_owner
#print axioms Chair.Descent.OneColor.nonzero_period

#print axioms Chair.Dissection.proper_frames
#print axioms Chair.Dissection.children_partition
#print axioms Chair.Dissection.covered_iff
#print axioms Chair.Dissection.r44_recenter

#print axioms Chair.Frequencies.exact_counts
#print axioms Chair.Frequencies.total_descendants
#print axioms Chair.Frequencies.count_error
#print axioms Chair.Frequencies.ordinary_positive

#print axioms Chair.GroupCells.fibre
#print axioms Chair.GroupCells.partition_iff
#print axioms Chair.GroupCells.stabilizer_action

#print axioms Chair.Junctions.three_each
#print axioms Chair.Junctions.rules_correct
#print axioms Chair.Junctions.outward_words

#print axioms Chair.Lifts.no_exception
#print axioms Chair.Lifts.exactly_two

#print axioms Chair.Offsets.contains_line
#print axioms Chair.Offsets.coefficients
#print axioms Chair.Offsets.cancel
#print axioms Chair.Offsets.cyclic_separates
#print axioms Chair.Offsets.admissible_odd
#print axioms Chair.Offsets.cyclic_obstruction

#print axioms Chair.Panels.numbering
#print axioms Chair.Panels.recover_table
#print axioms Chair.Panels.seam_count
#print axioms Chair.Panels.label_check
#print axioms Chair.Panels.binary_matches
#print axioms Chair.Panels.classification

#print axioms Chair.Rotations.axes_complete
#print axioms Chair.Rotations.catalogue_correct
#print axioms Chair.Rotations.rotation_witness
#print axioms Chair.Rotations.no_drift
#print axioms Chair.Rotations.no_symmetry
#print axioms Chair.Rotations.steps_zero
#print axioms Chair.Rotations.power_translation
#print axioms Chair.Rotations.obstruction

#print axioms Chair.Transfers.transfers

#print axioms Chair.Transmission.transmission
#print axioms Chair.Transmission.ring_sizes

/- Verified shell search and reversal for registered tilings. -/
#print axioms Chair.Census.pivot_mem
#print axioms Chair.Census.pivot_none_iff
#print axioms Chair.Census.mem_search_pivot
#print axioms Chair.Census.compatible_iff
#print axioms Chair.Census.search_sound
#print axioms Chair.Census.search_complete
#print axioms Chair.Census.search_spec
#print axioms Chair.Census.search_equiv_first
#print axioms Chair.Census.fullShells_spec
#print axioms Chair.Census.binaryShells_spec
#print axioms Chair.Census.search_unique
#print axioms Chair.Census.search_exactly_once
#print axioms Chair.Census.fullPool_nodup
#print axioms Chair.Census.binaryPool_nodup
#print axioms Chair.Census.fullShells_unique
#print axioms Chair.Census.binaryShells_unique
#print axioms Chair.Census.ring_nodup
#print axioms Chair.Census.mem_ring_iff
#print axioms Chair.Census.touchesRoot_iff
#print axioms Chair.Census.displacement_bound
#print axioms Chair.Census.mem_allFrames_iff
#print axioms Chair.Census.mem_rotations_iff
#print axioms Chair.Census.mem_touchingFor_iff
#print axioms Chair.Census.mem_fullTouching_iff
#print axioms Chair.Census.mem_binaryTouching_iff
#print axioms Chair.Census.fullBetween_root
#print axioms Chair.Census.mem_fullPool_iff
#print axioms Chair.Census.mem_binaryPool_iff
#print axioms Chair.Census.across_indices
#print axioms Chair.Census.binaryBetween_iff_depth
#print axioms Chair.Census.fullBetween_implies_binaryBetween
#print axioms Chair.Census.proper_full_mem_binary
#print axioms Chair.Census.mem_across_iff
#print axioms Chair.Census.across_root_iff
#print axioms Chair.Census.transpose_spec
#print axioms Chair.Census.rotation_product
#print axioms Chair.Census.act_add
#print axioms Chair.Census.act_zero
#print axioms Chair.Census.act_compose
#print axioms Chair.Census.undo_act
#print axioms Chair.Census.act_inj
#print axioms Chair.Census.cell_inj
#print axioms Chair.Census.compose_cell
#print axioms Chair.Census.inverse_left
#print axioms Chair.Census.compose_root
#print axioms Chair.Census.across_move
#print axioms Chair.Census.binary_move_eq
#print axioms Chair.Census.move_binary
#print axioms Chair.Census.full_move_eq
#print axioms Chair.Census.move_full
#print axioms Chair.Census.GridTiling.shell
#print axioms Chair.Census.GridTiling.full_shell
#print axioms Chair.Census.GridTiling.binary_shell
#print axioms Chair.Census.GridTiling.move_binary_grid
#print axioms Chair.Census.FaceNeighbor.inverse
#print axioms Chair.Census.GridTiling.inverse_used
#print axioms Chair.Census.GridTiling.retained_shell
