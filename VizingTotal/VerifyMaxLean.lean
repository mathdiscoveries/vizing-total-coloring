/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import VizingTotal.Prisms
public import VizingTotal.FanPeel
public import VizingTotal.EquitableGDelta
public import VizingTotal.GalvinHDelta
public import VizingTotal.BipartiteTwoFactor
public import VizingTotal.SmallRegularRounding
public import VizingTotal.SmallCensus

/-!
# Max-Lean Pure-Kernel Axiom Audit (`VizingTotal.VerifyMaxLean`)

Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

Historical Max-Lean axiom audit: an explicitly enumerated subset of the public theorems
and lemmas in the 7 Max-Lean hardening modules, as listed when this hardening pass was
checked. Declarations added to these modules later (for example `PrismGraph_symm`,
`paper_fanpeel_full` and `paper_census_full`) are not listed here; the unified audit
`VizingTotal/Verify.lean` covers them. The modules are
`VizingTotal.Prisms`, `VizingTotal.FanPeel`, `VizingTotal.EquitableGDelta`,
`VizingTotal.GalvinHDelta`, `VizingTotal.BipartiteTwoFactor`,
`VizingTotal.SmallRegularRounding`, and `VizingTotal.SmallCensus`.
Each line must report ONLY a subset of `[propext, Classical.choice, Quot.sound]`.
-/

-- VizingTotal.Prisms (thm:prism)
#print axioms VizingTotal.prismGraph_five_eq_prismL10
#print axioms VizingTotal.prismNext_val
#print axioms VizingTotal.prismPrev_val
#print axioms VizingTotal.prismNext_bijective
#print axioms VizingTotal.prismPrev_next
#print axioms VizingTotal.prismNext_prev
#print axioms VizingTotal.prismGraph_isRegularOfDegree
#print axioms VizingTotal.prismGraph_maxDegree
#print axioms VizingTotal.card_edges_prismGraph
#print axioms VizingTotal.prismTopEdge_inj
#print axioms VizingTotal.prismBotEdge_inj
#print axioms VizingTotal.prismSpokeEdge_inj
#print axioms VizingTotal.prismTop_ne_bot
#print axioms VizingTotal.prismTop_ne_spoke
#print axioms VizingTotal.prismBot_ne_spoke
#print axioms VizingTotal.prismSeed_isTotalIndep
#print axioms VizingTotal.card_prismSeed
#print axioms VizingTotal.prism_alphaTotal_eq
#print axioms VizingTotal.prismTiles_internal_and_junctions
#print axioms VizingTotal.prism_four_coloring_of_rungCols
#print axioms VizingTotal.prism_type1_of_ne_five
#print axioms VizingTotal.prism_fracTotalEq_four_of_ne_five
#print axioms VizingTotal.chiTotalEq_of_isType1
#print axioms VizingTotal.chiTotalEq_of_isType2
#print axioms VizingTotal.paper_prism

-- VizingTotal.FanPeel (lem:fan, thm:fanpeel, lem:forestpeel)
#print axioms VizingTotal.deg_le_two_not_both_reachable
#print axioms VizingTotal.exists_colorMissingAt_of_card_lt
#print axioms VizingTotal.exists_colorMissingAt_of_degree_lt
#print axioms VizingTotal.exists_colorMissingAt_of_uncolored
#print axioms VizingTotal.kempeGraph_degree_le_two
#print axioms VizingTotal.kempeGraph_degree_le_one_of_missing
#print axioms VizingTotal.kempeSwapComp_endpoints_equiv
#print axioms VizingTotal.kempeSwapComp_eq_outside
#print axioms VizingTotal.kempeSwapComp_eq_inside
#print axioms VizingTotal.kempeSwapComp_isSome
#print axioms VizingTotal.kempeSwapComp_coloredEdges
#print axioms VizingTotal.kempeSwapComp_proper
#print axioms VizingTotal.kempeSwapComp_missing_inside_left
#print axioms VizingTotal.kempeSwapComp_missing_inside_right
#print axioms VizingTotal.kempeSwapComp_eq_none_iff
#print axioms VizingTotal.kempeSwapComp_missing_inside_other
#print axioms VizingTotal.kempeSwapComp_missing_outside
#print axioms VizingTotal.partial_edge_update_proper
#print axioms VizingTotal.partial_edge_update_coloredEdges
#print axioms VizingTotal.bipartite_edge_coloring
#print axioms VizingTotal.vizing_fan_lemma
#print axioms VizingTotal.edge_coloring_of_maxDeg_indep
#print axioms VizingTotal.deleteEdges_degree_le
#print axioms VizingTotal.deleteEdges_degree_lt_of_mem
#print axioms VizingTotal.exists_maximal_matching_avoiding
#print axioms VizingTotal.paper_fanpeel
#print axioms VizingTotal.paper_fanpeel_aux_corollary
#print axioms VizingTotal.paper_forestpeel

-- VizingTotal.EquitableGDelta (thm:gdeltaequitable)
#print axioms VizingTotal.recolorIndep_proper
#print axioms VizingTotal.card_colorClass_recolorIndep_last
#print axioms VizingTotal.card_colorClass_recolorIndep_castSucc
#print axioms VizingTotal.matA_matAInv
#print axioms VizingTotal.matAInv_inj
#print axioms VizingTotal.gDeltaStarColoring_priv
#print axioms VizingTotal.gDeltaStarColoring_term
#print axioms VizingTotal.gDeltaStarColoring_cross
#print axioms VizingTotal.gDeltaStarColoring_intEdge
#print axioms VizingTotal.gDeltaStarColoring_class_sizes
#print axioms VizingTotal.blockMatchEdge_color
#print axioms VizingTotal.blockMatchEdge_disjoint
#print axioms VizingTotal.blockMatchEdge_avoids_term
#print axioms VizingTotal.gDeltaStar_equitable_odd
#print axioms VizingTotal.gDeltaStar_equitable_even
#print axioms VizingTotal.paper_gDeltaStar_equitable

-- VizingTotal.GalvinHDelta (thm:hdelta, prop:hfour)
#print axioms VizingTotal.kernel_list_coloring
#print axioms VizingTotal.galvinArc_kernel_perfect
#print axioms VizingTotal.galvin_bipartite_list_edge_coloring
#print axioms VizingTotal.bipartite_list_total_colorable
#print axioms VizingTotal.bipartite_hasListTotalColoring_add_two
#print axioms VizingTotal.hDeltaStar_card_verts
#print axioms VizingTotal.hDeltaStar_isRegular
#print axioms VizingTotal.hDeltaStar_card_edges
#print axioms VizingTotal.hDeltaStar_has_four_cycle
#print axioms VizingTotal.hDeltaStarColoring_proper
#print axioms VizingTotal.hDeltaStar_isType1
#print axioms VizingTotal.hDeltaStar_forced_profile
#print axioms VizingTotal.hDeltaStar_equitable
#print axioms VizingTotal.hDeltaStar_not_list_colorable
#print axioms VizingTotal.hDeltaStar_four_one_list_per_block
#print axioms VizingTotal.paper_hDeltaStar
#print axioms VizingTotal.hFour_bipartite
#print axioms VizingTotal.hFour_isType1
#print axioms VizingTotal.paper_hFourFour

-- VizingTotal.BipartiteTwoFactor (thm:twofactor, thm:c2n, prop:c4split)
#print axioms VizingTotal.mem_mapEdgeIso_iff
#print axioms VizingTotal.mapTotalElemIso_adj_iff
#print axioms VizingTotal.isTotalIndep_map_iff
#print axioms VizingTotal.hasProperTotalColoring_of_iso
#print axioms VizingTotal.hasProperTotalColoring_iff_of_iso
#print axioms VizingTotal.chiTotalEq_iff_of_iso
#print axioms VizingTotal.maxDegree_eq_of_iso
#print axioms VizingTotal.isType1_iff_of_iso
#print axioms VizingTotal.isType2_iff_of_iso
#print axioms VizingTotal.fractionalTotalColoring_map_weight
#print axioms VizingTotal.fracTotalEq_iff_of_iso
#print axioms VizingTotal.knnMinus_isBipartiteParts
#print axioms VizingTotal.knnMinus_isRegular
#print axioms VizingTotal.paper_twofactor
#print axioms VizingTotal.fadd_fsub_cancel
#print axioms VizingTotal.fsub_fadd_cancel
#print axioms VizingTotal.fadd_comm
#print axioms VizingTotal.fadd_assoc
#print axioms VizingTotal.fadd_zero
#print axioms VizingTotal.fneg_fneg
#print axioms VizingTotal.fsub_fneg
#print axioms VizingTotal.fadd_left_inj
#print axioms VizingTotal.fadd_right_inj
#print axioms VizingTotal.hamCycleKnn_isTwoFactor
#print axioms VizingTotal.hamCycleKnn_isC4Free
#print axioms VizingTotal.connected_twoFactor_iso_hamCycleKnn
#print axioms VizingTotal.edgeShift_hamShiftEdge
#print axioms VizingTotal.edgeShift_ge_two
#print axioms VizingTotal.edgeShift_mapEdgeIso_hamAut
#print axioms VizingTotal.orbit_fractional_of_shifts
#print axioms VizingTotal.paper_c2n
#print axioms VizingTotal.c4SplitFactor_isTwoFactor
#print axioms VizingTotal.paper_c4split
#print axioms VizingTotal.knnMinus_iso_c4Split
#print axioms VizingTotal.paper_c4split_of_iso

-- VizingTotal.SmallRegularRounding (thm:nstar)
#print axioms VizingTotal.zeroRoundingGap_iff_of_iso
#print axioms VizingTotal.zeroRoundingGap_of_regular_type1
#print axioms VizingTotal.zeroRoundingGap_of_isEmpty
#print axioms VizingTotal.zeroRoundingGap_of_deg0
#print axioms VizingTotal.zeroRoundingGap_of_deg1
#print axioms VizingTotal.zeroRoundingGap_of_complete
#print axioms VizingTotal.regular_iso_of_le
#print axioms VizingTotal.compl_isRegular
#print axioms VizingTotal.regular_le_seven_zero_rounding_gap
#print axioms VizingTotal.cubic_eight_classify
#print axioms VizingTotal.cubic_eight_type2_iso_m8
#print axioms VizingTotal.paper_nstar

-- VizingTotal.SmallCensus (prop:census)
#print axioms VizingTotal.connected_iff_of_iso
#print axioms VizingTotal.isRegularOfDegree_iff_of_iso
#print axioms VizingTotal.deficiency_eq_of_iso
#print axioms VizingTotal.isConformable_iff_of_iso
#print axioms VizingTotal.gInv_iso
#print axioms VizingTotal.checkConnected_iff
#print axioms VizingTotal.maxDegree_eq_of_checkMaxDeg
#print axioms VizingTotal.hasProperTotalColoring_of_checkTotalCol
#print axioms VizingTotal.exists_frac_of_checkFracPrimal
#print axioms VizingTotal.t2_K2_props
#print axioms VizingTotal.t2_C4_props
#print axioms VizingTotal.t2_K4_props
#print axioms VizingTotal.t2_C5_props
#print axioms VizingTotal.t2_K33MinusE_props
#print axioms VizingTotal.t2_K33_props
#print axioms VizingTotal.t2_K6MinusK13K2_props
#print axioms VizingTotal.t2_K6MinusE_props
#print axioms VizingTotal.t2_K6_props
#print axioms VizingTotal.census_n2
#print axioms VizingTotal.census_n3
#print axioms VizingTotal.census_n4
#print axioms VizingTotal.census_n5
#print axioms VizingTotal.census_n6
#print axioms VizingTotal.cubic_eight_five_classes
#print axioms VizingTotal.petersen_no_three_edge_coloring
#print axioms VizingTotal.petersen_chiEdge_chiTotal
#print axioms VizingTotal.bridgedCubic10_no_three_edge_coloring
#print axioms VizingTotal.bridgedCubic10_chiEdge_chiTotal
#print axioms VizingTotal.tietze_no_three_edge_coloring
#print axioms VizingTotal.tietze_chiEdge_chiTotal
#print axioms VizingTotal.paper_census
