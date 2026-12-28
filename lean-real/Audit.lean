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
