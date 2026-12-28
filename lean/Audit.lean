import Chair

/- Public proof dependencies of this snapshot. -/

#print axioms Chair.BallSteps.ball_reduction

/- Begin standalone placement counts -/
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
/- End standalone placement counts -/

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

/- Registered shell and hierarchy proofs -/

/- Axial -/
#print axioms Chair.Census.relative_offset
#print axioms Chair.Census.undo_pose
#print axioms Chair.Census.around_original
#print axioms Chair.Census.axial_facts
#print axioms Chair.Census.GridTiling.around_root
#print axioms Chair.Census.axial_in_shell
#print axioms Chair.Census.outer_step_of_shell
#print axioms Chair.Census.core_of_no_axis

/- BinaryOwners -/
#print axioms Chair.Census.Sparse.binary_owners

/- BinaryTreeCheck -/
#print axioms Chair.Census.Sparse.binary_tree_check
#print axioms Chair.Census.Sparse.binary_leaf_count

/- Branch -/
#print axioms Chair.Census.shell_upper_bound

/- BranchSplit -/
#print axioms Chair.Census.branchCheck_of_children

/- CensusTransfer -/
#print axioms Chair.Census.distinct_of_codes
#print axioms Chair.Census.Represents.used_subset
#print axioms Chair.Census.Represents.used_le
#print axioms Chair.Census.Represents.reversal
#print axioms Chair.Census.Represents.length_le
#print axioms Chair.Census.Represents.converse
#print axioms Chair.Census.shell_lower_bounds
#print axioms Chair.Census.shell_exact_counts

/- CoreParity -/
#print axioms Chair.Census.GroupAt.outer_offset
#print axioms Chair.Census.group_outer_exists
#print axioms Chair.Census.group_parity
#print axioms Chair.Census.OuterAt.translate
#print axioms Chair.Census.center_period_even

/- Erasure -/
#print axioms Chair.Census.displacement_of_containment
#print axioms Chair.Census.center_of_containment
#print axioms Chair.Census.GridTiling.integral_shift
#print axioms Chair.Census.GridTiling.center_of_unmarked

/- ExampleStats -/
#print axioms Chair.Census.Examples.full_distinct
#print axioms Chair.Census.Examples.binary_distinct
#print axioms Chair.Census.Examples.full_sizes
#print axioms Chair.Census.Examples.binary_sizes

/- Existence -/
#print axioms Chair.Census.level_legal
#print axioms Chair.Census.limit_pair
#print axioms Chair.Census.limit_frame
#print axioms Chair.Census.seed_tiling
#print axioms Chair.Census.registered_binary_aperiodic

/- FullOwners -/
#print axioms Chair.Census.Sparse.full_owners

/- FullTreeCheck -/
#print axioms Chair.Census.Sparse.full_tree_check
#print axioms Chair.Census.Sparse.full_leaf_count

/- GroupGeometry -/
#print axioms Chair.Census.GroupAt.mem
#print axioms Chair.Census.GroupAt.child_outer
#print axioms Chair.Census.group_footprint

/- Grouping -/
#print axioms Chair.Census.child_self
#print axioms Chair.Census.pose_assoc
#print axioms Chair.Census.pose_cancel
#print axioms Chair.Census.GridTiling.group_iff
#print axioms Chair.Census.GridTiling.child_of_filled
#print axioms Chair.Census.GridTiling.unique_group
#print axioms Chair.Census.GridTiling.grouping
#print axioms Chair.Census.GridTiling.grouping_unique

/- Improper -/
#print axioms Chair.Census.Sparse.fullPool_perm
#print axioms Chair.Census.Sparse.fullPool_length
#print axioms Chair.Census.Sparse.fullPool_improper

/- Inflation -/
#print axioms Chair.Census.inflate_covers
#print axioms Chair.Census.inflate_siblings
#print axioms Chair.Census.inflate_pair

/- LemmaOne -/
#print axioms Chair.Census.full_upper
#print axioms Chair.Census.binary_upper
#print axioms Chair.Census.full_exhaustive
#print axioms Chair.Census.binary_exhaustive
#print axioms Chair.Census.shell_counts
#print axioms Chair.Census.type_counts
#print axioms Chair.Census.lemma_one
#print axioms Chair.Census.GridTiling.binary_classification
#print axioms Chair.Census.GridTiling.full_proper

/- LocalGroup -/
#print axioms Chair.Census.GridTiling.hole_neighbor
#print axioms Chair.Census.GridTiling.hole_displacement
#print axioms Chair.Census.GridTiling.hole_owner
#print axioms Chair.Census.partner_hole
#print axioms Chair.Census.Classified.core_of_partners
#print axioms Chair.Census.partner_neighbor
#print axioms Chair.Census.Classified.core_iff_group
#print axioms Chair.Census.GridTiling.filled_neighbor

/- Outer -/
#print axioms Chair.Census.GridTiling.shell_at
#print axioms Chair.Census.GridTiling.outer_step
#print axioms Chair.Census.GridTiling.outer_class
#print axioms Chair.Census.diagonal_odd
#print axioms Chair.Census.GridTiling.outer_hole

/- Owners -/
#print axioms Chair.Census.poseAt_cell
#print axioms Chair.Census.screen_full
#print axioms Chair.Census.screen_binary

/- ParentGrid -/
#print axioms Chair.Census.expand_inj
#print axioms Chair.Census.expand_of_parity
#print axioms Chair.Census.expanded_group_footprint
#print axioms Chair.Census.site_of_mem
#print axioms Chair.Census.parent_occupancy

/- Parity -/
#print axioms Chair.Census.axial_closure
#print axioms Chair.Census.GridTiling.unique_full_parity
#print axioms Chair.Census.GridTiling.axial_class

/- Period -/
#print axioms Chair.Census.GridTiling.some_group
#print axioms Chair.Census.GridTiling.outer_parity
#print axioms Chair.Census.GridTiling.common_parity
#print axioms Chair.Census.GridTiling.halve_period
#print axioms Chair.Census.outer_period
#print axioms Chair.Census.GridTiling.parent_center
#print axioms Chair.Census.GridTiling.parent_period

/- PropositionOne -/
#print axioms Chair.Census.GridTiling.group_disjoint
#print axioms Chair.Census.GridTiling.parent_grid
#print axioms Chair.Census.GridTiling.no_center_period
#print axioms Chair.Census.GridTiling.no_unmarked_period
#print axioms Chair.Census.GridTiling.no_doubled_shift
#print axioms Chair.Census.proposition_one

/- Reject -/
#print axioms Chair.Census.rejectFull_safe
#print axioms Chair.Census.rejectBinary_safe

/- Seams -/
#print axioms Chair.Census.parent_match

/- SeedChecks -/
#print axioms Chair.Census.sibling_closed
#print axioms Chair.Census.seam_closed
#print axioms Chair.Census.ordinary_binary

/- SeedLimit -/
#print axioms Chair.Census.seed_facts
#print axioms Chair.Census.level_mono
#print axioms Chair.Census.level_frame
#print axioms Chair.Census.level_cover
#print axioms Chair.Census.limit_cover

/- SeedMotion -/
#print axioms Chair.Census.relative_move
#print axioms Chair.Census.inflate_relative
#print axioms Chair.Census.adjacent_spec
#print axioms Chair.Census.adjacent_unmove
#print axioms Chair.Census.adjacent_of_across
#print axioms Chair.Census.ordinary_matches

/- ShellTypes -/
#print axioms Chair.Census.shellSignature_perm
#print axioms Chair.Census.Classified.perm
#print axioms Chair.Census.Examples.full_proper
#print axioms Chair.Census.Examples.retained_classification
#print axioms Chair.Census.Examples.type_counts
#print axioms Chair.Census.full_proper_of_represents
#print axioms Chair.Census.classified_of_represents
#print axioms Chair.Census.Represents.countSignature_le
#print axioms Chair.Census.type_counts_of_represents
#print axioms Chair.Census.Classified.core_partners
#print axioms Chair.Census.GridTiling.classified_shell
#print axioms Chair.Census.GridTiling.proper_neighbor

/- Valid -/
#print axioms Chair.Census.Examples.full_valid
#print axioms Chair.Census.Examples.binary_valid

/- Witness -/
#print axioms Chair.Census.fullPair_sound
#print axioms Chair.Census.binaryPair_sound
#print axioms Chair.Census.fullCandidate_sound
#print axioms Chair.Census.binaryCandidate_sound
#print axioms Chair.Census.fullWitness_sound
#print axioms Chair.Census.binaryWitness_sound

/- Signed frames and contact closure -/

/- FrameChoice -/
#print axioms Chair.Census.proper_frame
#print axioms Chair.Census.proper_center
#print axioms Chair.Census.proper_cells
#print axioms Chair.Census.proper_binary

/- Stabilizers -/
#print axioms Chair.Census.binary_stabilizer
#print axioms Chair.Census.full_stabilizer
#print axioms Chair.Census.reflected_substitution
#print axioms Chair.Census.proper_representative

/- Signed -/
#print axioms Chair.Census.GridTiling.normalize_binary
#print axioms Chair.Census.normalize_partition
#print axioms Chair.Census.normalize_centers
#print axioms Chair.Census.GridTiling.signed_no_center_period
#print axioms Chair.Census.GridTiling.signed_no_period
#print axioms Chair.Census.GridTiling.forget_vectors
#print axioms Chair.Census.registered_aperiodicity

/- SeedChecks -/
#print axioms Chair.Census.near_of_adjacent

/- ContactClosure -/
#print axioms Chair.Census.retained_seam_closed
#print axioms Chair.Census.mem_siblingContacts
#print axioms Chair.Census.mem_contactStep
#print axioms Chair.Census.contact_closure
#print axioms Chair.Census.contact_counts

/- Extension -/
#print axioms Chair.Census.GridTiling.relative_retained
#print axioms Chair.Census.GridTiling.contact_in_extension
#print axioms Chair.Census.GridTiling.add_vectors
#print axioms Chair.Census.same_partitions

/- Grid completion and symmetry orders -/

/- Completion -/
#print axioms Chair.Census.ring_site
#print axioms Chair.Census.Packing.advance
#print axioms Chair.Census.Packing.complete_ring
#print axioms Chair.Census.Packing.neighbor
#print axioms Chair.Census.grid_completion

/- Cone -/
#print axioms Chair.Orthant.cone_inside
#print axioms Chair.Orthant.corner_axes

/- Cuts -/
#print axioms Chair.Cuts.coincide
#print axioms Chair.Cuts.same_intervals
#print axioms Chair.Cuts.slice_protected
#print axioms Chair.Cuts.same_squares

/- GapDefs -/
#print axioms Chair.Census.gap_sizes

/- GapPass -/
#print axioms Chair.Census.blocked_one_sound
#print axioms Chair.Census.pass_one
#print axioms Chair.Census.blocked_two_sound
#print axioms Chair.Census.pass_two

/- GapStats -/
#print axioms Chair.Census.surviving_one
#print axioms Chair.Census.surviving_two
#print axioms Chair.Census.gap_counts

/- GapTree -/
#print axioms Chair.Census.gapCheck_sound
#print axioms Chair.Census.pass_of_triples

/- HandLocal -/
#print axioms Chair.Census.GridTiling.move_full_grid
#print axioms Chair.Census.GridTiling.hand_local
#print axioms Chair.Census.GridTiling.common_hand

/- HandPropagation -/
#print axioms Chair.Census.GridTiling.propagate_faces
#print axioms Chair.Census.GridTiling.propagate_hand

/- MarkedBound -/
#print axioms Chair.Census.marked_bound

/- MarkedContacts -/
#print axioms Chair.Census.marked_extension
#print axioms Chair.Census.GridTiling.marked_contact
#print axioms Chair.Census.GridTiling.adjacent_iff_marked

/- Orthant -/
#print axioms Chair.Orthant.nonnegative_axes
#print axioms Chair.Orthant.no_opposite_pair
#print axioms Chair.Orthant.cube_vertex

/- Pairing -/
#print axioms Chair.Census.Paired.packing
#print axioms Chair.Census.PartialChair.packing
#print axioms Chair.Census.Paired.guarantees
#print axioms Chair.Census.PartialChair.complete
#print axioms Chair.Census.GridTiling.paired
#print axioms Chair.Census.local_iff_grid

/- PartialGrid -/
#print axioms Chair.Census.Packing.recenter
#print axioms Chair.Census.occupied_local
#print axioms Chair.Census.Guaranteed.localize
#print axioms Chair.Census.Guaranteed.including_tile
#print axioms Chair.Census.Packing.owners

/- Porous -/
#print axioms Chair.Census.Porous.packing
#print axioms Chair.Census.Porous.periods
#print axioms Chair.Census.Porous.periodic
#print axioms Chair.Census.Porous.every_hole
#print axioms Chair.Census.Porous.missing
#print axioms Chair.Census.Porous.counterexample

/- PorousCells -/
#print axioms Chair.Census.Porous.class_counts
#print axioms Chair.Census.Porous.same_class
#print axioms Chair.Census.Porous.site_classes
#print axioms Chair.Census.Porous.all_classes
#print axioms Chair.Census.Porous.frames
#print axioms Chair.Census.Porous.separate
#print axioms Chair.Census.Porous.occupied_iff

/- PorousConnected -/
#print axioms Chair.Census.Porous.connected

/- PorousPairs -/
#print axioms Chair.Census.Porous.paired

/- Protected -/
#print axioms Chair.Census.mem_edgeGuards
#print axioms Chair.Census.protected_table
#print axioms Chair.Census.protected_edges

/- RegisteredC -/
#print axioms Chair.Census.GridTiling.hierarchy
#print axioms Chair.Census.registered_binary_rule

/- SeedSymmetry -/
#print axioms Chair.Census.seed_frame_counts
#print axioms Chair.Census.marked_seed_symmetry
#print axioms Chair.Census.bare_seed_symmetry
#print axioms Chair.Census.seed_symmetries

/- Sharp -/
#print axioms Chair.Census.Enumerates.perm
#print axioms Chair.Census.symmetry_bounds
#print axioms Chair.Census.seed_enumerations
#print axioms Chair.Census.proposition_two

/- SignedMoves -/
#print axioms Chair.Census.signed_product
#print axioms Chair.Census.signed_undo
#print axioms Chair.Census.signed_redo
#print axioms Chair.Census.proper_move

/- SymInj -/
#print axioms Chair.Census.nodup_bound
#print axioms Chair.Census.MarkedSym.bare
#print axioms Chair.Census.bare_inj
#print axioms Chair.Census.marked_inj
#print axioms Chair.Census.bare_bound

/- TwoHands -/
#print axioms Chair.Census.contact_reflection
#print axioms Chair.Census.exchange_twice
#print axioms Chair.Census.exchange_spec
#print axioms Chair.Census.exchange_cells
#print axioms Chair.Census.GridTiling.other_hand
#print axioms Chair.Census.GridTiling.normalize_other
#print axioms Chair.Census.GridTiling.normalize_self
#print axioms Chair.Census.GridTiling.distinct_hands
#print axioms Chair.Census.GridTiling.recover_hand
#print axioms Chair.Census.two_directions

/- Spatial cubes and registration -/

/- FrameChoice -/
#print axioms Chair.Census.proper_panel

/- Pairing -/
#print axioms Chair.Census.paired_of_steps

/- AreaRule -/
#print axioms Chair.Spatial.AreaRule.exposed

/- BoxCover -/
#print axioms Chair.Spatial.finite_box_cover

/- CellChart -/
#print axioms Chair.Spatial.corner_transport

/- CenterSpace -/
#print axioms Chair.Spatial.RepresentsPose.center
#print axioms Chair.Spatial.center_iff_grid
#print axioms Chair.Spatial.registered_no_center_period
#print axioms Chair.Spatial.chart_center
#print axioms Chair.Spatial.chart_no_center_period

/- Chart -/
#print axioms Chair.Spatial.chart_onto
#print axioms Chair.Spatial.pull_coord
#print axioms Chair.Spatial.pull_contains
#print axioms Chair.Spatial.pull_inside

/- ChooseAxes -/
#print axioms Chair.Spatial.choose_axes

/- ComposeChart -/
#print axioms Chair.Spatial.cube_of_coord
#print axioms Chair.Spatial.toSeed_part
#print axioms Chair.Spatial.compose_chart

/- Corner -/
#print axioms Chair.Spatial.incident_cube
#print axioms Chair.Spatial.corner_from_open
#print axioms Chair.Spatial.corner_at_origin

/- CornerCell -/
#print axioms Chair.Spatial.neighbor_box
#print axioms Chair.Spatial.avoid_open_neighbors
#print axioms Chair.Spatial.corner_alignment
#print axioms Chair.Spatial.dot_axis
#print axioms Chair.Spatial.aligned_cell

/- CubeClosed -/
#print axioms Chair.Spatial.dot_box
#print axioms Chair.Spatial.coord_box
#print axioms Chair.Spatial.cube_closed

/- CubeMotion -/
#print axioms Chair.Spatial.dot_move
#print axioms Chair.Spatial.dot_expand
#print axioms Chair.Spatial.coord_move
#print axioms Chair.Spatial.coord_origin

/- EncodeFrame -/
#print axioms Chair.Spatial.encode_frame
#print axioms Chair.Spatial.place_frame

/- ExposedRule -/
#print axioms Chair.Spatial.ExposedRule.rectangles

/- FacePatch -/
#print axioms Chair.Spatial.bottom_coord
#print axioms Chair.Spatial.bottom_projection
#print axioms Chair.Spatial.bottom_patch
#print axioms Chair.Spatial.bottom_whole

/- GridPoints -/
#print axioms Chair.Spatial.axial_normal
#print axioms Chair.Spatial.site_plus
#print axioms Chair.Spatial.site_minus
#print axioms Chair.Spatial.lower_plus
#print axioms Chair.Spatial.lower_minus
#print axioms Chair.Spatial.lower_onto
#print axioms Chair.Spatial.lower_injective

/- GuardTransport -/
#print axioms Chair.Spatial.registered_rotation
#print axioms Chair.Spatial.guard_transport

/- LayerCells -/
#print axioms Chair.Spatial.axis_target
#print axioms Chair.Spatial.axis_neighbor
#print axioms Chair.Spatial.axis_below

/- LayerFaces -/
#print axioms Chair.Spatial.layer_inside
#print axioms Chair.Spatial.under_face

/- LocalFinite -/
#print axioms Chair.Spatial.Cube.entry_bound
#print axioms Chair.Spatial.local_finite

/- MarkedSquare -/
#print axioms Chair.Spatial.marked_square

/- NoExtras -/
#print axioms Chair.Spatial.Cube.inhabited_inside
#print axioms Chair.Spatial.floor_cell
#print axioms Chair.Spatial.grid_covers_space
#print axioms Chair.Spatial.no_extras

/- OneCube -/
#print axioms Chair.Spatial.register_frame
#print axioms Chair.Spatial.register_one
#print axioms Chair.Spatial.registered_embedded
#print axioms Chair.Spatial.registered_corner

/- OpenBox -/
#print axioms Chair.Spatial.Near.inter
#print axioms Chair.Spatial.inside_near

/- OrderField -/
#print axioms Chair.Spatial.field_laws
#print axioms Chair.Spatial.small_linear

/- PanelCoord -/
#print axioms Chair.Spatial.panel_coord

/- PanelHeight -/
#print axioms Chair.Spatial.face_slot

/- PanelRead -/
#print axioms Chair.Spatial.read_below
#print axioms Chair.Spatial.read_above

/- PanelTouch -/
#print axioms Chair.Spatial.point_across
#print axioms Chair.Spatial.touch_across

/- PartCoordinates -/
#print axioms Chair.Spatial.lower_oriented
#print axioms Chair.Spatial.transport_part

/- PlaneAxis -/
#print axioms Chair.Spatial.plane_axis

/- PlaneCover -/
#print axioms Chair.Spatial.plane_cover

/- PorousSpatial -/
#print axioms Chair.Census.Porous.saturated
#print axioms Chair.Census.Porous.maximal
#print axioms Chair.Spatial.porous_no_completion

/- Rational -/
#print axioms Chair.Spatial.rational_floor

/- RealizeArea -/
#print axioms Chair.Spatial.realized_colors
#print axioms Chair.Spatial.realized_area

/- RealizeGrid -/
#print axioms Chair.Spatial.realized_separated
#print axioms Chair.Spatial.realized_cover

/- RealizePose -/
#print axioms Chair.Spatial.pose_normal
#print axioms Chair.Spatial.pose_exists
#print axioms Chair.Spatial.pose_part_coord
#print axioms Chair.Spatial.pose_unique

/- RectangleChange -/
#print axioms Chair.Spatial.RectangleRule.change

/- RectangleRule -/
#print axioms Chair.Spatial.chart_sep
#print axioms Chair.Spatial.chart_cover

/- RegisteredSep -/
#print axioms Chair.Spatial.AtCell.unique_lower
#print axioms Chair.Spatial.represents_unique
#print axioms Chair.Spatial.parts_disjoint
#print axioms Chair.Spatial.registered_sep

/- RigidSpace -/
#print axioms Chair.Spatial.isometry_chart
#print axioms Chair.Spatial.isometry_iff_seed
#print axioms Chair.Spatial.isometry_bijective

/- Sampling -/
#print axioms Chair.Spatial.finite_net
#print axioms Chair.Spatial.finite_net3

/- SeedChart -/
#print axioms Chair.Spatial.coord_seedInv
#print axioms Chair.Spatial.seedInv_coord
#print axioms Chair.Spatial.toSeed_coord
#print axioms Chair.Spatial.toSeed_part_coord
#print axioms Chair.Spatial.toSeed_separated
#print axioms Chair.Spatial.toSeed_cover
#print axioms Chair.Spatial.coord_distance
#print axioms Chair.Spatial.seed_chart

/- ShiftPart -/
#print axioms Chair.Spatial.cell_alignment
#print axioms Chair.Spatial.part_alignment
#print axioms Chair.Spatial.coords_cell

/- ShortMoves -/
#print axioms Chair.Spatial.Along.weaken
#print axioms Chair.Spatial.Along.both
#print axioms Chair.Spatial.Along.witness
#print axioms Chair.Spatial.along_three
#print axioms Chair.Spatial.along_interval
#print axioms Chair.Spatial.move_to_inside
#print axioms Chair.Spatial.inside_in_box

/- SolidSpace -/
#print axioms Chair.Spatial.solid_center
#print axioms Chair.Spatial.SolidPeriod.centers

/- SolidTiling -/
#print axioms Chair.Spatial.Separated.solid_disjoint
#print axioms Chair.Spatial.solid_tiling_iff

/- SpatialBinary -/
#print axioms Chair.Spatial.spatial_binary
#print axioms Chair.Spatial.noPoints_law
#print axioms Chair.Spatial.rational_binary

/- SpatialCompletion -/
#print axioms Chair.Spatial.complete_chart
#print axioms Chair.Spatial.spatial_registration
#print axioms Chair.Spatial.spatial_center_aperiodic

/- SpatialPairing -/
#print axioms Chair.Spatial.rectangle_paired

/- Tangent -/
#print axioms Chair.Spatial.contains_inward
#print axioms Chair.Spatial.inward_cone
#print axioms Chair.Spatial.inward_segment
#print axioms Chair.Spatial.inward_rays

-- Shared unmarked substitution lemmas
#print axioms Chair.Census.bare_cells
#print axioms Chair.Census.children_bare

-- BallConnectivity.lean
#print axioms Chair.BallSteps.paper_connected

-- BallPacking.lean
#print axioms Chair.BallPacking.edits_table
#print axioms Chair.BallPacking.reciprocal
#print axioms Chair.BallPacking.after_iff
#print axioms Chair.BallPacking.partition

-- BallRestoration.lean
#print axioms Chair.BallPacking.restored_overlap
#print axioms Chair.BallPacking.restore

-- BallTest.lean

-- Flicker.lean
#print axioms Chair.Census.Flicker.Xₐ.forget
#print axioms Chair.Census.Flicker.color_projects
#print axioms Chair.Census.Flicker.X₃.project
#print axioms Chair.Census.Flicker.ordinary_iff
#print axioms Chair.Census.Flicker.choose_projects
#print axioms Chair.Census.Flicker.color_iff
#print axioms Chair.Census.Flicker.arrows_iff
#print axioms Chair.Census.Flicker.connected
#print axioms Chair.Census.Flicker.realize_projects
#print axioms Chair.Census.Flicker.realize_injective
#print axioms Chair.Census.Flicker.recover
#print axioms Chair.Census.Flicker.realize_iff
#print axioms Chair.Census.Flicker.X₃.ordinary
#print axioms Chair.Census.Flicker.X₃.add_arrows
#print axioms Chair.Census.Flicker.arrow_iff_color
#print axioms Chair.Census.Flicker.choices_iff
#print axioms Chair.Census.Flicker.two_lifts
#print axioms Chair.Census.Flicker.image_iff
#print axioms Chair.Census.Flicker.arrow_image_iff
#print axioms Chair.Census.Flicker.missing_iff
#print axioms Chair.Census.Flicker.pigment_faithful
#print axioms Chair.Census.Flicker.faithful
#print axioms Chair.Census.Flicker.exceptional_obstruction
#print axioms Chair.Census.Flicker.ordinary_example

-- JunctionDescent.lean
#print axioms Chair.Census.Junction.shift_eq
#print axioms Chair.Census.Junction.id_rot
#print axioms Chair.Census.Junction.child_frame
#print axioms Chair.Census.Junction.frame_inflate
#print axioms Chair.Census.Junction.ascend
#print axioms Chair.Census.Junction.unique_corner
#print axioms Chair.Census.Junction.parent
#print axioms Chair.Census.Junction.out_iff
#print axioms Chair.Census.Junction.edge_data
#print axioms Chair.Census.Junction.outside_origin
#print axioms Chair.Census.Junction.forced
#print axioms Chair.Census.Junction.contains_star
#print axioms Chair.Census.Junction.star_info
#print axioms Chair.Census.Junction.far_mem
#print axioms Chair.Census.Junction.star_unique
#print axioms Chair.Census.Junction.parent_contains
#print axioms Chair.Census.Junction.exact_edges

-- JunctionLimit.lean
#print axioms Chair.Census.Junction.patch_frame
#print axioms Chair.Census.Junction.patch_step
#print axioms Chair.Census.Junction.patch_mono
#print axioms Chair.Census.Junction.match_patch
#print axioms Chair.Census.Junction.match_tiling
#print axioms Chair.Census.Junction.same_partition
#print axioms Chair.Census.Junction.seed_eq
#print axioms Chair.Census.Junction.patch_legal
#print axioms Chair.Census.Junction.tiling_pair
#print axioms Chair.Census.Junction.legal_limit
#print axioms Chair.Census.Junction.starts
#print axioms Chair.Census.Junction.every_patch
#print axioms Chair.Census.Junction.determined
#print axioms Chair.Census.Junction.six_iff
#print axioms Chair.Census.Junction.centered_limit
#print axioms Chair.Census.Junction.classify_centered

-- JunctionTable.lean
#print axioms Chair.Census.Junction.first_mem
#print axioms Chair.Census.Junction.table
#print axioms Chair.Census.Junction.choice_spec
#print axioms Chair.Census.Junction.choice_data
#print axioms Chair.Census.Junction.neighbor
#print axioms Chair.Census.Junction.star_data
#print axioms Chair.Census.Junction.star_separation
#print axioms Chair.Census.Junction.seeds
#print axioms Chair.Census.Junction.pair_counts
#print axioms Chair.Census.Junction.directed_iff
#print axioms Chair.Census.Junction.no_both
#print axioms Chair.Census.Junction.across_exception
#print axioms Chair.Census.Junction.far_data

-- ShellCounts.lean
#print axioms Chair.Census.Shells.tower
#print axioms Chair.Census.Shells.Tower.legal
#print axioms Chair.Census.Shells.mem_step
#print axioms Chair.Census.Shells.Tower.live
#print axioms Chair.Census.Shells.Tower.covers
#print axioms Chair.Census.Shells.Tower.unique
#print axioms Chair.Census.Shells.Tower.nodup
#print axioms Chair.Census.Shells.Tower.shells
#print axioms Chair.Census.Shells.Tower.length
#print axioms Chair.Census.Shells.Tower.counts
#print axioms Chair.Census.Shells.Tower.error
#print axioms Chair.Census.Shells.Tower.ordinary

-- ShellDiameter.lean
#print axioms Chair.Census.Shells.Tower.diameter

-- ShellGeometry.lean
#print axioms Chair.Census.Shells.Has.perm
#print axioms Chair.Census.Shells.input
#print axioms Chair.Census.Shells.output_iff
#print axioms Chair.Census.Shells.parent_of
#print axioms Chair.Census.Shells.descend

-- ShellNames.lean
#print axioms Chair.Census.Shells.complete
#print axioms Chair.Census.Shells.unique
#print axioms Chair.Census.Shells.incidence
#print axioms Chair.Census.Shells.incident_iff
#print axioms Chair.Census.Shells.no_H
#print axioms Chair.Census.Shells.shell_exists
#print axioms Chair.Census.Shells.has_shell
#print axioms Chair.Census.Shells.shell_iff
#print axioms Chair.Census.Shells.named_transitions
#print axioms Chair.Census.Shells.child_names

-- ShellOccurrence.lean
#print axioms Chair.Census.Shells.eighty_one
#print axioms Chair.Census.Shells.eighteen
#print axioms Chair.Census.Shells.exceptional_names
#print axioms Chair.Census.Shells.four_each
#print axioms Chair.Census.Shells.occurs
#print axioms Chair.Census.Shells.seventeen
#print axioms Chair.Census.Shells.search_outputs
#print axioms Chair.Census.Shells.patterns_distinct
#print axioms Chair.Census.Shells.special_iff

-- ShellTable.lean
#print axioms Chair.Census.Shells.names_complete
#print axioms Chair.Census.Shells.sizes
#print axioms Chair.Census.Shells.row_counts
#print axioms Chair.Census.Shells.named
#print axioms Chair.Census.Shells.transitions

-- TheoremD.lean
#print axioms Chair.Census.Junction.unshift
#print axioms Chair.Census.Junction.translate_zero
#print axioms Chair.Census.Junction.translate_add
#print axioms Chair.Census.Junction.translate_legal
#print axioms Chair.Census.Junction.adjacent_shift
#print axioms Chair.Census.Junction.far_shift
#print axioms Chair.Census.Junction.shift_edge
#print axioms Chair.Census.Junction.shift_corner
#print axioms Chair.Census.Junction.anchor
#print axioms Chair.Census.Junction.classify
#print axioms Chair.Census.Junction.unique_class
#print axioms Chair.Census.Junction.partition_translate
#print axioms Chair.Census.Junction.all_pairs
#print axioms Chair.Census.Junction.theoremD

-- TheoremE.lean
#print axioms Chair.Census.Flicker.ordinary_seed
#print axioms Chair.Census.Flicker.replace_exception
#print axioms Chair.Census.Flicker.erase_projection
#print axioms Chair.Census.Flicker.same_erased
#print axioms Chair.Census.Flicker.six_missing
#print axioms Chair.Census.Flicker.theoremE
