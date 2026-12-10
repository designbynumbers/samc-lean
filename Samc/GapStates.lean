module

public import Samc.GapStatesCanonical

public section

namespace Samc

universe u

/-- Lemma 2.9 (`lem:gap-states-connected`):
"Any two states T \ D, T \ D' are connected by a sequence of swaps."

Both deleted sets have k T-edges and both resulting graphs are states.
The word "states" is essential: cardinality k alone does not ensure this.
Swaps may leave T and intermediate overlaps are unrestricted. -/
theorem lem_gap_states_connected {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k)
    (D D' : Finset (Sym2 V)) (hD : IsGapSet G T k D) (hD' : IsGapSet G T k D') :
    BySwaps G k (removeEdges T D) (removeEdges T D') := by
  classical
  obtain ⟨C, x, hx, haccess⟩ : ∃ (C : T.ConnectedComponent) (x : V),
      x ∈ C.supp ∧ GapStates.LeafAccess (G := G) C x := by
    rcases subsingleton_or_nontrivial T.ConnectedComponent with hsingle | hmany
    · let := hsingle
      obtain ⟨x⟩ := hsetup.connected.nonempty
      refine ⟨T.connectedComponentMk x, x, rfl, Or.inl ?_⟩
      intro v
      exact Subsingleton.elim _ _
    · let := hmany
      obtain ⟨C, x, y, hx, hy, hxy, hconn⟩ :=
        GapStates.exists_leaf_with_transfer hsetup.connected hsetup.factor.1
      exact ⟨C, x, hx, Or.inr ⟨y, hy, hxy, hconn⟩⟩
  obtain ⟨O⟩ := GapStates.exists_cycle_order hsetup.factor hsetup.bipartite C x hx
  obtain ⟨_, hto⟩ := GapStates.reach_canonical hsetup D hD O haccess
  obtain ⟨_, hto'⟩ := GapStates.reach_canonical hsetup D' hD' O haccess
  exact hto.trans hto'.reverse

#print axioms lem_gap_states_connected

end Samc
