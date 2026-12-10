module

public import Samc

-- Statement-review diagnostics only; this file proves nothing.
#check Samc.IsTwoFactor
#check Samc.IsState
#check Samc.SwapAt
#check Samc.Swap
#check Samc.q
#check Samc.neighborhood
#check Samc.IsMaximalNeighborhood
#check Samc.thm_samc_connected
#check Samc.thm_main
#check Samc.lem_completion
#check Samc.lem_gap_transport
#check Samc.lem_edge_swaps
#check Samc.lem_F_is_T
#check Samc.lem_gap_states_connected
#check Samc.gap_transport_general
#check Samc.stuck_iff_noSlides_of_gap
#check Samc.lem_edge_swaps_printed
#check Samc.thm_main_for_gapSet

-- Completed results: only propext, Classical.choice, and Quot.sound are permitted.
#print axioms Samc.thm_samc_connected
#print axioms Samc.thm_main
#print axioms Samc.thm_main_for_gapSet
#print axioms Samc.gap_transport_general
#print axioms Samc.lem_gap_transport
#print axioms Samc.lem_edge_swaps
#print axioms Samc.lem_F_is_T
#print axioms Samc.lem_gap_states_connected

-- Supporting foundations and the retained counterexample have no sorryAx.
#print axioms Samc.exchange_isState
#print axioms Samc.SwapAt.reverse
#print axioms Samc.overlap_le_of_maximal
#print axioms Samc.IsState.card_edges_add
#print axioms Samc.Findings.completion_picture_counterexample

-- Completion and the elementary gap-transport constructions are fully proved.
#print axioms Samc.no_colored_crossing
#print axioms Samc.no_caseTwo
#print axioms Samc.lem_completion
#print axioms Samc.guarded_slide
#print axioms Samc.alternating_gap_transport
