module

public import Samc.Main

public section

namespace Samc

universe u

/-- Theorem 1.1 (`thm:samc-connected`):
"If G is a simple, connected, bipartite graph with a spanning subgraph F
which is a union of rings of length > 2k, SAMC is ergodic on fully packed
configurations inside G with k chains and an arbitrary number of rings."

The witness called F here in the paper is named T, as in Section 2.
The conclusion is exactly the requested reflexive-transitive closure of swaps.
The proof uses Theorem 2.4 and finiteness/maximal neighborhoods, as in
the paper's corollary proof. -/
theorem thm_samc_connected {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (hconnected : G.Connected) (hbipartite : G.IsBipartite)
    (hfactor : IsTwoFactor G T) (hlong : LongCycles T k)
    (Γ Γ' : SimpleGraph V) (hΓ : IsState G k Γ) (hΓ' : IsState G k Γ') :
    Relation.ReflTransGen (Swap G k) Γ Γ' := by
  let hsetup : StandingHypotheses G T k := ⟨hk, hconnected, hbipartite, hfactor, hlong⟩
  -- Finiteness puts each state in a maximal neighborhood.
  obtain ⟨A, hA, hsubA⟩ := exists_maximalNeighborhood_containing (T := T) hΓ
  obtain ⟨B, hB, hsubB⟩ := exists_maximalNeighborhood_containing (T := T) hΓ'
  have hΓA : Γ ∈ A := hsubA ⟨hΓ, le_rfl, .refl⟩
  have hΓ'B : Γ' ∈ B := hsubB ⟨hΓ', le_rfl, .refl⟩
  -- Theorem 2.4 identifies these two maximal neighborhoods.
  obtain ⟨D, _, _, hunique⟩ := thm_main G T k hsetup
  have hAB : A = B := (hunique A hA).trans (hunique B hB).symm
  have hΓ'A : Γ' ∈ A := hAB.symm ▸ hΓ'B
  -- Membership connects both states to the center, with no intermediate q bound.
  obtain ⟨Δ, _, heq⟩ := hA.1
  rw [heq] at hΓA hΓ'A
  exact hΓA.2.2.reverse.trans hΓ'A.2.2

-- Trust audit: the numbered results still inherit any unfinished dependencies.
#print axioms lem_F_is_T
#print axioms thm_main
#print axioms thm_main_for_gapSet
#print axioms thm_samc_connected
#print axioms StandingHypotheses.exists_gapSet
#print axioms exists_maximalNeighborhood_containing

end Samc
