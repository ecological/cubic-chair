import ChairReal

#check Chair.Spatial.RealSpace.theoremC
#print axioms Chair.Spatial.spatial_binary

-- Edges.lean
#print axioms Chair.Spatial.RealSpace.edge_null
#print axioms Chair.Spatial.RealSpace.panel_edges_null
#print axioms Chair.Spatial.RealSpace.closed_disagreement_iff

-- Euclidean.lean
#print axioms Chair.Spatial.RealSpace.dist_sq
#print axioms Chair.Spatial.RealSpace.isometry_iff_sq
#print axioms Chair.Spatial.RealSpace.placement_apply
#print axioms Chair.Spatial.RealSpace.placement_symm_apply
#print axioms Chair.Spatial.RealSpace.isometry_iff_placement
#print axioms Chair.Spatial.RealSpace.placement_bijective
#print axioms Chair.Spatial.RealSpace.coord_mem_shape
#print axioms Chair.Spatial.RealSpace.mem_tile
#print axioms Chair.Spatial.RealSpace.mem_centers
#print axioms Chair.Spatial.RealSpace.centers_period_iff
#print axioms Chair.Spatial.RealSpace.mem_tiles
#print axioms Chair.Spatial.RealSpace.tiles_image_iff
#print axioms Chair.Spatial.RealSpace.tiles_period_iff

-- EuclideanHierarchy.lean
#print axioms Chair.Spatial.RealSpace.Supertiles.unique
#print axioms Chair.Spatial.RealSpace.Supertiles.view_level
#print axioms Chair.Spatial.RealSpace.euclidean_hierarchy

-- EuclideanSymmetry.lean
#print axioms Chair.Spatial.RealSpace.inCoords_injective
#print axioms Chair.Spatial.RealSpace.inCoords_rigid
#print axioms Chair.Spatial.RealSpace.exists_inCoords
#print axioms Chair.Spatial.RealSpace.isometry_lists
#print axioms Chair.Spatial.RealSpace.tile_symmetry_iff
#print axioms Chair.Spatial.RealSpace.tile_symmetry_list
#print axioms Chair.Spatial.RealSpace.placement_toSeed
#print axioms Chair.Spatial.RealSpace.tile_toSeed
#print axioms Chair.Spatial.RealSpace.tiles_seedFamily
#print axioms Chair.Spatial.RealSpace.conjugate_apply
#print axioms Chair.Spatial.RealSpace.stabilizer_iff
#print axioms Chair.Spatial.RealSpace.seed_stabilizer_iff
#print axioms Chair.Spatial.RealSpace.transport_lists
#print axioms Chair.Spatial.RealSpace.tile_symmetry_chart
#print axioms Chair.Spatial.RealSpace.grid_lists
#print axioms Chair.Spatial.RealSpace.plane_dist_sq
#print axioms Chair.Spatial.RealSpace.linearMatrix_placement
#print axioms Chair.Spatial.RealSpace.linearMatrix_sub
#print axioms Chair.Spatial.RealSpace.linearMatrix_trans
#print axioms Chair.Spatial.RealSpace.linearMatrix_id
#print axioms Chair.Spatial.RealSpace.proper_conjugate
#print axioms Chair.Spatial.RealSpace.linearMatrix_grid
#print axioms Chair.Spatial.RealSpace.det_grid
#print axioms Chair.Spatial.RealSpace.proper_grid
#print axioms Chair.Spatial.RealSpace.proper_grid_iff
#print axioms Chair.Spatial.RealSpace.solid_correspondence
#print axioms Chair.Spatial.RealSpace.solid_symmetries
#print axioms Chair.Spatial.RealSpace.seed_symmetries
#print axioms Chair.Spatial.RealSpace.marked_bounds_of_iff
#print axioms Chair.Spatial.RealSpace.seed_marked_of_iff

-- Hierarchy.lean
#print axioms Chair.Spatial.RepresentsPose.gridSolid_eq
#print axioms Chair.Spatial.RepresentsPose.proper_gridSolid
#print axioms Chair.Spatial.closedSite_magnify
#print axioms Chair.Spatial.gridSolid_magnify
#print axioms Chair.Spatial.magnify_bijective
#print axioms Chair.Spatial.levelMap_bijective
#print axioms Chair.Spatial.levelMap_distance
#print axioms Chair.Spatial.levelSolid_iff
#print axioms Chair.Spatial.levelSolid_zero
#print axioms Chair.Spatial.levelSolid_union
#print axioms Chair.Spatial.CompleteChart.level_zero
#print axioms Chair.Spatial.parent_unique
#print axioms Chair.Spatial.CompleteChart.geometricHierarchy
#print axioms Chair.Spatial.Recognition.corners_iff
#print axioms Chair.Spatial.Recognition.axial_iff
#print axioms Chair.Spatial.Recognition.distance_grid
#print axioms Chair.Spatial.Recognition.cast_inj
#print axioms Chair.Spatial.Recognition.distance_three
#print axioms Chair.Spatial.Recognition.distance_four
#print axioms Chair.Spatial.Recognition.outside_corner
#print axioms Chair.Spatial.Recognition.Similarity.center_iff
#print axioms Chair.Spatial.Recognition.level_similarity
#print axioms Chair.Spatial.Recognition.level_center
#print axioms Chair.Spatial.Recognition.peer_iff
#print axioms Chair.Spatial.Recognition.selects_iff
#print axioms Chair.Spatial.Recognition.unique_selection
#print axioms Chair.Spatial.Recognition.copy_selects
#print axioms Chair.Spatial.Recognition.copy_center_unique
#print axioms Chair.Spatial.Recognition.location_unique
#print axioms Chair.Spatial.Recognition.copy_exact
#print axioms Chair.Spatial.Recognition.copy_unique
#print axioms Chair.Spatial.Recognition.cluster_image
#print axioms Chair.Spatial.Recognition.canonical_copy
#print axioms Chair.Spatial.Recognition.merge_children
#print axioms Chair.Spatial.Recognition.physical_step
#print axioms Chair.Spatial.Recognition.levels_unique
#print axioms Chair.Spatial.CompleteChart.physicalHierarchy

-- Ink.lean
#print axioms Chair.Spatial.RealSpace.world_eq
#print axioms Chair.Spatial.RealSpace.picture_proper
#print axioms Chair.Spatial.RealSpace.picture_inj

-- Lebesgue.lean
#print axioms Chair.Spatial.RealSpace.real_floor
#print axioms Chair.Spatial.RealSpace.null_empty
#print axioms Chair.Spatial.RealSpace.null_laws
#print axioms Chair.Spatial.RealSpace.real_binary

-- Marked.lean
#print axioms Chair.Spatial.RealSpace.decorated_eq
#print axioms Chair.Spatial.RealSpace.erase
#print axioms Chair.Spatial.RealSpace.painted_grid
#print axioms Chair.Spatial.RealSpace.carry_grid
#print axioms Chair.Spatial.RealSpace.marked_grid_iff
#print axioms Chair.Spatial.RealSpace.marked_chart_iff
#print axioms Chair.Spatial.RealSpace.painted_seedFamily
#print axioms Chair.Spatial.RealSpace.carry_injective
#print axioms Chair.Spatial.RealSpace.marked_correspondence
#print axioms Chair.Spatial.RealSpace.marked_symmetries
#print axioms Chair.Spatial.RealSpace.seed_marked_symmetries

-- Panels.lean
#print axioms Chair.Spatial.RealSpace.near_iff
#print axioms Chair.Spatial.RealSpace.closed_iff
#print axioms Chair.Spatial.RealSpace.coord_continuous
#print axioms Chair.Spatial.RealSpace.panel_closed
#print axioms Chair.Spatial.RealSpace.face_iff_within
#print axioms Chair.Spatial.RealSpace.face_iff_interior

-- Registration.lean
#print axioms Chair.Spatial.RealSpace.closed_shape
#print axioms Chair.Spatial.RealSpace.interior_tile
#print axioms Chair.Spatial.RealSpace.mem_square
#print axioms Chair.Spatial.RealSpace.chart_square
#print axioms Chair.Spatial.RealSpace.sharedArea_iff
#print axioms Chair.Spatial.RealSpace.euclidean_iff
#print axioms Chair.Spatial.RealSpace.seed_frames
#print axioms Chair.Spatial.RealSpace.seed_exists
#print axioms Chair.Spatial.RealSpace.solids_eq
#print axioms Chair.Spatial.RealSpace.boxCenters_eq
#print axioms Chair.Spatial.RealSpace.registration

-- Symmetry.lean
#print axioms Chair.Spatial.gridDiff
#print axioms Chair.Spatial.gridOnPoints
#print axioms Chair.Spatial.intInj
#print axioms Chair.Spatial.pointInj
#print axioms Chair.Spatial.gridMotion_inj
#print axioms Chair.Spatial.gridMotion_isometry
#print axioms Chair.Spatial.centers_force_grid
#print axioms Chair.Spatial.SolidSymmetry.centers
#print axioms Chair.Spatial.SolidSymmetry.grid
#print axioms Chair.Spatial.signedRows
#print axioms Chair.Spatial.signedCoord
#print axioms Chair.Spatial.motionCoord
#print axioms Chair.Spatial.lowerMotion
#print axioms Chair.Spatial.cellMotion
#print axioms Chair.Spatial.outline_eq
#print axioms Chair.Spatial.signedSite
#print axioms Chair.Spatial.mappedCells
#print axioms Chair.Spatial.outlineMotion
#print axioms Chair.Spatial.sameOutline
#print axioms Chair.Spatial.RepresentsPose.seedInv_eq
#print axioms Chair.Spatial.regSigned
#print axioms Chair.Spatial.gridMotion_iff_bare
#print axioms Chair.Spatial.solid_symmetry_iff
#print axioms Chair.Spatial.motion_list
#print axioms Chair.Spatial.solid_symmetry_bound
#print axioms Chair.Spatial.registered_realized
#print axioms Chair.Spatial.seed_solid_symmetries
#print axioms Chair.Spatial.gridMotion_compose

-- TheoremC.lean
#print axioms Chair.Spatial.RealSpace.common_grid
#print axioms Chair.Spatial.RealSpace.symmetry_orders
#print axioms Chair.Spatial.RealSpace.sharp_orders
#print axioms Chair.Spatial.RealSpace.theoremC

-- BallCavity.lean
#print axioms Chair.BallTopology.three_neighbors
#print axioms Chair.BallTopology.grid_separation
#print axioms Chair.BallTopology.rebase_tiles
#print axioms Chair.BallTopology.root_registered
#print axioms Chair.BallTopology.demand_table
#print axioms Chair.BallTopology.cavity
#print axioms Chair.BallTopology.grid_demands

-- BallConstruction.lean
#print axioms Chair.BallTopology.binary_edit
#print axioms Chair.BallTopology.edit_inj
#print axioms Chair.BallTopology.symmetry_descent
#print axioms Chair.BallTopology.edited_count
#print axioms Chair.BallTopology.edited_bound
#print axioms Chair.BallTopology.theoremB_construction

-- BallFinal.lean
#print axioms Chair.BallTopology.Search.Final.enlarged_ok
#print axioms Chair.BallTopology.Search.final_rule

-- BallFinalTables.lean

-- BallGeometry.lean
#print axioms Chair.BallTopology.cube_compact
#print axioms Chair.BallTopology.solid_cons
#print axioms Chair.BallTopology.solid_compact
#print axioms Chair.BallTopology.active_mem
#print axioms Chair.BallTopology.active_ne
#print axioms Chair.BallTopology.center_coord
#print axioms Chair.BallTopology.outer_mem
#print axioms Chair.BallTopology.inner_mem
#print axioms Chair.BallTopology.cube_ball

-- BallInitial.lean
#print axioms Chair.BallTopology.Search.choice_of_owner
#print axioms Chair.BallTopology.Search.initial_choices

-- BallInitialData.lean
#print axioms Chair.BallTopology.Search.Initial.accounted

-- BallLive.lean

-- BallNeighborhood.lean
#print axioms Chair.BallTopology.chart_neighborhood
#print axioms Chair.BallTopology.local_owners_of_neighborhood

-- BallOptions.lean
#print axioms Chair.BallTopology.Search.choices_count

-- BallPrune.lean
#print axioms Chair.BallTopology.Search.live30_valid

-- BallRadial.lean
#print axioms Chair.BallTopology.Radius.closed
#print axioms Chair.BallTopology.Radius.continuous_move
#print axioms Chair.BallTopology.Radius.fixed
#print axioms Chair.BallTopology.Radius.bij
#print axioms Chair.BallTopology.compact_equiv
#print axioms Chair.BallTopology.paste

-- BallRealization.lean
#print axioms Chair.BallTopology.index_site
#print axioms Chair.BallTopology.cube_site
#print axioms Chair.BallTopology.placed_mem
#print axioms Chair.BallTopology.realize_cells
#print axioms Chair.BallTopology.edit_frame
#print axioms Chair.BallTopology.edit_cell
#print axioms Chair.BallTopology.edited_proper
#print axioms Chair.BallTopology.edited_tiling
#print axioms Chair.BallTopology.realization

-- BallRecognition.lean
#print axioms Chair.BallTopology.no_other_component
#print axioms Chair.BallTopology.recovery
#print axioms Chair.BallTopology.bound_of_local_owners

-- BallReduction.lean
#print axioms Chair.BallTopology.deletion
#print axioms Chair.BallTopology.reduce_ball
#print axioms Chair.BallTopology.paper_ball

-- BallReject.lean

-- BallRejectSound.lean
#print axioms Chair.BallTopology.Search.keep_owner
#print axioms Chair.BallTopology.Search.reject_sound

-- BallRigidity.lean
#print axioms Chair.BallTopology.paper_rigid

-- BallRound1.lean
#print axioms Chair.BallTopology.Search.stage1

-- BallRound2.lean
#print axioms Chair.BallTopology.Search.stage2

-- BallRound3.lean
#print axioms Chair.BallTopology.Search.stage3

-- BallRound4.lean
#print axioms Chair.BallTopology.Search.stage4

-- BallRound5.lean
#print axioms Chair.BallTopology.Search.stage5

-- BallRound6.lean
#print axioms Chair.BallTopology.Search.stage6

-- BallRound7.lean
#print axioms Chair.BallTopology.Search.stage7

-- BallRound8.lean
#print axioms Chair.BallTopology.Search.stage8

-- BallSearch.lean
#print axioms Chair.BallTopology.Search.unit_right
#print axioms Chair.BallTopology.Search.undo
#print axioms Chair.BallTopology.Search.redo
#print axioms Chair.BallTopology.Search.relative_mem
#print axioms Chair.BallTopology.Search.around
#print axioms Chair.BallTopology.Search.root_cell
#print axioms Chair.BallTopology.Search.hit_relative
#print axioms Chair.BallTopology.Search.coexist_ok
#print axioms Chair.BallTopology.Search.initial_valid
#print axioms Chair.BallTopology.Search.options_ok
#print axioms Chair.BallTopology.Search.complete_ok
#print axioms Chair.BallTopology.Search.narrow_valid
#print axioms Chair.BallTopology.Search.stars_ok
#print axioms Chair.BallTopology.Search.grow_ok
#print axioms Chair.BallTopology.Search.survivors_valid
#print axioms Chair.BallTopology.Search.sound
#print axioms Chair.BallTopology.Search.rule_of_test
#print axioms Chair.BallTopology.theoremB_of_test

-- BallStages.lean
#print axioms Chair.BallTopology.Search.start_elimination
#print axioms Chair.BallTopology.Search.batch_ok
#print axioms Chair.BallTopology.Search.combine_dead
#print axioms Chair.BallTopology.Search.shorten
#print axioms Chair.BallTopology.Search.end_elimination

-- BallSymmetry.lean
#print axioms Chair.BallTopology.physical
#print axioms Chair.BallTopology.edit_exists
#print axioms Chair.BallTopology.edited_iff
#print axioms Chair.BallTopology.symmetry_lift
#print axioms Chair.BallTopology.eight_symmetries

-- BallVertexData.lean
#print axioms Chair.BallTopology.Landmarks.four_exposed
#print axioms Chair.BallTopology.Landmarks.all_vertices
#print axioms Chair.BallTopology.Landmarks.rigid

-- CenterRegistration.lean
#print axioms Chair.Lattice.registered_iff
#print axioms Chair.Lattice.corollaryOne

-- EqualityLabels.lean
#print axioms Chair.Spatial.RealSpace.Labels.label_eq
#print axioms Chair.Spatial.RealSpace.Labels.binary_iff
#print axioms Chair.Spatial.RealSpace.Labels.periodic_tiling
#print axioms Chair.Spatial.RealSpace.Labels.periodic_period
#print axioms Chair.Spatial.RealSpace.Labels.propositionFive
#print axioms Chair.Spatial.RealSpace.Labels.two_labels_suffice

-- GroupBridge.lean
#print axioms Chair.Lattice.center_mem
#print axioms Chair.Lattice.center_interior
#print axioms Chair.Lattice.geometric_iff
#print axioms Chair.Lattice.stabilizer_trivial
#print axioms Chair.Lattice.group_corollary
#print axioms Chair.Lattice.disjoint_solids

-- LatticeGroup.lean
#print axioms Chair.Lattice.frame_count
#print axioms Chair.Lattice.pose_signed
#print axioms Chair.Lattice.pose_injective
#print axioms Chair.Lattice.mul_eq
#print axioms Chair.Lattice.pose_mul
#print axioms Chair.Lattice.point_mul
#print axioms Chair.Lattice.finite_tile
#print axioms Chair.Lattice.partition_iff
#print axioms Chair.Lattice.rigid_coords
#print axioms Chair.Lattice.motion_injective
#print axioms Chair.Lattice.motion_mul
#print axioms Chair.Lattice.motion_one
#print axioms Chair.Lattice.motion_center
#print axioms Chair.Lattice.voxel_move
#print axioms Chair.Lattice.solid_move

-- NetworkAlignCopy.lean
#print axioms Chair.Network.reanchor
#print axioms Chair.Network.translate_registered

-- NetworkAlignment.lean
#print axioms Chair.Network.field_alignment
#print axioms Chair.Network.translated_mem
#print axioms Chair.Network.center_occupied
#print axioms Chair.Network.translated_period
#print axioms Chair.Network.regions_iff_cells
#print axioms Chair.Network.regions_iff_projections
#print axioms Chair.Network.region_existence
#print axioms Chair.Network.region_count
#print axioms Chair.Network.normalized_iff

-- NetworkAsymmetry.lean
#print axioms Chair.Lattice.asymmetric_of_stabilizer
#print axioms Chair.Lattice.asymmetric_from_chart
#print axioms Chair.Network.asymmetric_of_normal_form
#print axioms Chair.Network.constructed_asymmetric
#print axioms Chair.Network.group_of_normal_form

-- NetworkAxis.lean

-- NetworkCavity.lean
#print axioms Chair.Network.Cavity.direct_onto
#print axioms Chair.Network.Cavity.direct_coords
#print axioms Chair.Network.Cavity.three_walls
#print axioms Chair.Network.Cavity.chart_separation
#print axioms Chair.Network.Cavity.bottom
#print axioms Chair.Network.chart_links

-- NetworkClasses.lean
#print axioms Chair.Network.shift_motion
#print axioms Chair.Network.at_placement
#print axioms Chair.Network.represents_unique
#print axioms Chair.Network.represents_exists

-- NetworkConnected.lean
#print axioms Chair.Network.Connectivity.valid_iff
#print axioms Chair.Network.Connectivity.inside_bare
#print axioms Chair.Network.Connectivity.margin
#print axioms Chair.Network.Connectivity.edit_iff
#print axioms Chair.Network.Connectivity.beyond_not_mem
#print axioms Chair.Network.Connectivity.intact
#print axioms Chair.Network.Connectivity.safe_chair
#print axioms Chair.Network.Connectivity.attached
#print axioms Chair.Network.bare_face_path
#print axioms Chair.Network.chair_connected

-- NetworkCorollary.lean
#print axioms Chair.Network.offset_placement
#print axioms Chair.Network.registered_classes
#print axioms Chair.Network.group_registration
#print axioms Chair.Network.corollaryOne

-- NetworkCross.lean
#print axioms Chair.Network.AxisCross.aligned
#print axioms Chair.Network.cross_axes

-- NetworkEdge.lean
#print axioms Chair.Network.edge_away_from_edits
#print axioms Chair.Network.edge_quadrant
#print axioms Chair.Network.singular_edge
#print axioms Chair.Network.edge_form
#print axioms Chair.Network.edge_frontier

-- NetworkField.lean
#print axioms Chair.Network.orbit_table
#print axioms Chair.Network.orbit_coverage
#print axioms Chair.Network.block_counts
#print axioms Chair.Network.weight_range
#print axioms Chair.Network.two_probes
#print axioms Chair.Network.simultaneous
#print axioms Chair.Network.mask_partition_iff
#print axioms Chair.Network.direction_partition

-- NetworkInteriors.lean
#print axioms Chair.Network.allows_open
#print axioms Chair.Network.choose_cube

-- NetworkLines.lean
#print axioms Chair.Network.block_mem
#print axioms Chair.Network.block_closed
#print axioms Chair.Network.block_inside
#print axioms Chair.Network.block_dense
#print axioms Chair.Network.axis_line

-- NetworkLinks.lean
#print axioms Chair.Network.reciprocal
#print axioms Chair.Network.separated
#print axioms Chair.Network.forced

-- NetworkLogical.lean
#print axioms Chair.Network.AtGrid.signed
#print axioms Chair.Network.logical_unique
#print axioms Chair.Network.logical_link
#print axioms Chair.Network.logical_cover
#print axioms Chair.Network.logical_match
#print axioms Chair.Network.logical_full
#print axioms Chair.Network.logical_grid

-- NetworkNodes.lean
#print axioms Chair.Network.dbl_inj
#print axioms Chair.Network.act_scale
#print axioms Chair.Network.act_sub
#print axioms Chair.Network.inside_unpack
#print axioms Chair.Network.node_iff
#print axioms Chair.Network.inside_blocks
#print axioms Chair.Network.node_rotate

-- NetworkPacking.lean
#print axioms Chair.Network.owns_bare
#print axioms Chair.Network.ambient_cover
#print axioms Chair.Network.ambient_unique
#print axioms Chair.Network.bare_partition
#print axioms Chair.Network.bare_occupancy

-- NetworkPatch.lean
#print axioms Chair.Network.looking_tiles
#print axioms Chair.Network.region_cover

-- NetworkPorts.lean

-- NetworkProjection.lean
#print axioms Chair.Network.projection_onto

-- NetworkRealization.lean
#print axioms Chair.Network.physical_eq
#print axioms Chair.Network.placements_proper
#print axioms Chair.Network.realize_partition
#print axioms Chair.Network.realize_networks
#print axioms Chair.Network.theoremA_construction
#print axioms Chair.Network.corollaryOne_of_asymmetry

-- NetworkRecognition.lean
#print axioms Chair.Network.common_axes
#print axioms Chair.Network.registered_copy
#print axioms Chair.Network.recognize

-- NetworkRecovery.lean
#print axioms Chair.Network.asymmetric_of_recovered
#print axioms Chair.Network.group_of_recovery

-- NetworkRegion.lean
#print axioms Chair.Network.network_region
#print axioms Chair.Network.occupied_move
#print axioms Chair.Network.regions_tile

-- NetworkRigid.lean
#print axioms Chair.Network.Rigidity.signed_frame
#print axioms Chair.Network.Rigidity.rigidity
#print axioms Chair.Network.chair_rigid

-- NetworkSlices.lean
#print axioms Chair.Network.view_tiles
#print axioms Chair.Network.cell_links
#print axioms Chair.Network.Classes.cover
#print axioms Chair.Network.Classes.unique
#print axioms Chair.Network.Classes.logical_tiling
#print axioms Chair.Network.Classes.part_eq
#print axioms Chair.Network.Classes.partition

-- NetworkStabilizer.lean
#print axioms Chair.Network.placements_stabilizer
#print axioms Chair.Network.free_group_example

-- NetworkSymmetry.lean
#print axioms Chair.Network.centers_no_translation
#print axioms Chair.Network.network_rigidity
#print axioms Chair.Network.network_proper
#print axioms Chair.Network.network_trivial

-- NetworkTips.lean
#print axioms Chair.Network.socket_faces
#print axioms Chair.Network.heart
#print axioms Chair.Network.tip_degree

-- NetworkTransfers.lean
#print axioms Chair.Network.Matched.reverse
#print axioms Chair.Network.matched_transfer
#print axioms Chair.Network.chair_partition
#print axioms Chair.Network.chair_occupancy

-- NetworkUnit.lean
#print axioms Chair.Network.unit_image
#print axioms Chair.Network.unit_tiling
#print axioms Chair.Network.unit_axis

-- NetworkVolume.lean
#print axioms Chair.Network.node_count
#print axioms Chair.Network.block_digits
#print axioms Chair.Network.low_eq
#print axioms Chair.Network.bare_count
#print axioms Chair.Network.transfer_data
#print axioms Chair.Network.edits_count
#print axioms Chair.Network.pegs_outside
#print axioms Chair.Network.unpack_surjective
#print axioms Chair.Network.sockets_inside
#print axioms Chair.Network.chair_count
#print axioms Chair.Network.example_count

-- ProjectionBounds.lean
#print axioms Chair.Offsets.projects_coprime_six
#print axioms Chair.Offsets.projection_lower_bound
#print axioms Chair.Offsets.direction_projects
#print axioms Chair.Offsets.progression_divisor
#print axioms Chair.Offsets.progression_iff
#print axioms Chair.Offsets.proposition_four
#print axioms Chair.Offsets.projects_iff_separates
#print axioms Chair.Offsets.offset_obstruction

-- PropositionSix.lean
#print axioms Chair.Census.Shells.window_error
#print axioms Chair.Census.Shells.uniform_frequencies
#print axioms Chair.Census.Shells.propositionSix

-- ShellEstimate.lean
#print axioms Chair.Census.Shells.Tower.score_bound
#print axioms Chair.Census.Shells.Tower.envelope
#print axioms Chair.Census.Shells.Tower.estimate

-- ShellWindow.lean
#print axioms Chair.Census.Shells.mem_window
#print axioms Chair.Census.Shells.window_lower
#print axioms Chair.Census.Shells.window_upper

-- TheoremA.lean
#print axioms Chair.Network.propositionThree
#print axioms Chair.Network.theoremA
#print axioms Chair.Network.example_eleven

-- TheoremB.lean
#print axioms Chair.BallTopology.theoremB_bound
#print axioms Chair.BallTopology.theoremB
