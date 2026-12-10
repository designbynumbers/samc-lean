module

public import Samc.EdgeSwaps

-- Audits confined to this worker's modules. All declarations, including
-- numbered 2.7 and its printed corollary, use only the standard three axioms.
-- Key checks also appear in EdgeSwaps so its prescribed build runs them.
#print axioms Samc.first_double_occupancy
#print axioms Samc.gap_transport_first_double_induction
#print axioms Samc.gap_transport_general
#print axioms Samc.lem_gap_transport
#print axioms Samc.stuck_iff_noSlides_of_gap
#print axioms Samc.transfer_gap_to_degree_two_edge
#print axioms Samc.transfer_preserves_gapSet
#print axioms Samc.cycleGraph_connected
#print axioms Samc.transport_on_factor_path
#print axioms Samc.cover_cycle_edge_with_occupied_neighbor
#print axioms Samc.fill_gap_on_unstuck_cycle
#print axioms Samc.cover_edge_on_unstuck_cycle
#print axioms Samc.other_degree_two_on_cycle
#print axioms Samc.fill_gap_preserving_neighbor
#print axioms Samc.prepare_transfer_receiver
#print axioms Samc.unstick_adjacent_cycle
#print axioms Samc.unstick_cycle
#print axioms Samc.gap_to_transfer_vertex
#print axioms Samc.gap_to_adjacent_full_cycle
#print axioms Samc.bring_gap_to_gap_free_cycle
#print axioms Samc.lem_edge_swaps
#print axioms Samc.lem_edge_swaps_printed
