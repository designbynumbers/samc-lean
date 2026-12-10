module

public import Samc.MainGapSet
public import Mathlib.Order.Preorder.Finite

@[expose] public section

noncomputable section

namespace Samc

open SimpleGraph

universe u
variable {V : Type u} [Fintype V]

/-- Finitely many states give finitely many neighborhoods. Every state's
neighborhood is contained in a maximal one, under inclusion. -/
lemma exists_maximalNeighborhood_containing {G T Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) :
    ∃ N, IsMaximalNeighborhood G T k N ∧ neighborhood G T k Γ ⊆ N := by
  classical
  let S := neighborhood G T k '' stateSpace G k
  have hfinite : S.Finite := Set.toFinite _
  have hmem : neighborhood G T k Γ ∈ S := ⟨Γ, hΓ, rfl⟩
  obtain ⟨N, hsub, hN, hmax⟩ := hfinite.exists_le_maximal hmem
  refine ⟨N, ⟨?_, ?_⟩, hsub⟩
  · obtain ⟨Δ, hΔ, heq⟩ := hN
    exact ⟨Δ, hΔ, heq.symm⟩
  · intro Δ hΔ hsub'
    exact hmax (show neighborhood G T k Δ ∈ S from ⟨Δ, hΔ, rfl⟩) hsub'

/-- All states contained in T have the same overlap, |V| minus k. -/
lemma q_gapSet_eq {G T : SimpleGraph V} {k : ℕ} {D D' : Finset (Sym2 V)}
    (hD : IsGapSet G T k D) (hD' : IsGapSet G T k D') :
    q T (removeEdges T D) = q T (removeEdges T D') := by
  classical
  rw [q_eq_card_edges_of_le (show removeEdges T D ≤ T from T.deleteEdges_le D),
    q_eq_card_edges_of_le (show removeEdges T D' ≤ T from T.deleteEdges_le D')]
  have h := hD.2.2.card_edges_add
  have h' := hD'.2.2.card_edges_add
  omega

end Samc
