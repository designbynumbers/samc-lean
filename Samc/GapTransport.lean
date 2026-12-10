module

public import Samc.GapTransportInduction

public section

namespace Samc

universe u

/-- Review-approved general form for the uses of Lemma 2.6: P contains
e_0,...,e_n and is a simple path; the additional occupied edge bc is distinct
from e_n and either closes the cycle at a or ends outside P. Only edges of
P are changed. The alternating slides and first-double-occupancy induction
are proved in GapTransportAlternating and GapTransportInduction.
The auxiliary uses only local graph hypotheses, so it can be applied by 2.7
on an arbitrary F and by 2.9 on the restricted host. Bipartiteness is not
required for this local argument; even a closing three-cycle guard gives
a legal swap. The approved four-vertex SlideAt definition is unchanged. -/
theorem gap_transport_general {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ)
    (Γ : SimpleGraph V) (hΓ : IsState G k Γ)
    {a b : V} (P : G.Walk a b) (hpath : P.IsPath)
    (e₀ eₙ : Sym2 V) (middle : List (Sym2 V))
    (hedges : P.edges = e₀ :: (middle ++ [eₙ]))
    (hgap : Gap G Γ e₀) (hendpoint : Endpoint Γ a)
    (hoccupied : Occupied Γ eₙ) (c : V) (hguard : Γ.Adj b c)
    (hguard_ne : s(b, c) ≠ eₙ) (hc : c = a ∨ c ∉ P.support)
    (hinterior : InteriorEdgesContained Γ P) :
    ∃ Γ' : SimpleGraph V, IsState G k Γ' ∧
      BySwapsWithin G k P.edgeSet Γ Γ' ∧ Occupied Γ' e₀ ∧ Gap G Γ' eₙ := by
  exact gap_transport_first_double_induction hΓ P hpath e₀ eₙ
    (by simp [hedges]) (by
      rw [hedges, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
      rfl) hgap.2 hendpoint hoccupied
    c hguard hguard_ne hinterior

/-- Lemma 2.6 (`lem:gap-transport`), with the approved starting-endpoint reading:
"Let P = e_0, ..., e_n, e_{n+1} be a path in G so that e_0 is an unoccupied
edge incident to an endpoint and e_n, e_{n+1} are occupied. Assume that each
interior vertex of P has all Γ-edges contained in P. Then, there is a sequence
of swaps leaving e_n unoccupied and e_0 occupied, which only moves gaps on P."

The starting vertex a is the endpoint, as approved in the statement review.
The list middle represents e_1,...,e_{n-1}; n = 0 has contradictory
occupancy assumptions, so only the nonvacuous n ≥ 1 case is displayed.
The general path-plus-occupied-edge form supplies this corollary by dropping
the last edge and using it as the occupied guard. -/
theorem lem_gap_transport {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k)
    (Γ : SimpleGraph V) (hΓ : IsState G k Γ)
    {a b : V} (P : G.Walk a b) (hpath : P.IsPath)
    (e₀ eₙ eNext : Sym2 V) (middle : List (Sym2 V))
    (hedges : P.edges = e₀ :: (middle ++ [eₙ, eNext]))
    (hgap : Gap G Γ e₀)
    (hendpoint : Endpoint Γ a)
    (hoccupied : Occupied Γ eₙ) (hnext : Occupied Γ eNext)
    (hinterior : InteriorEdgesContained Γ P) :
    ∃ Γ' : SimpleGraph V, IsState G k Γ' ∧
      BySwapsWithin G k P.edgeSet Γ Γ' ∧
      Occupied Γ' e₀ ∧ Gap G Γ' eₙ := by
  classical
  have hlast : P.edges.getLast? = some eNext := by
    rw [hedges, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have heNext : s(P.penultimate, b) = eNext := by
    simpa using List.getLast_of_getLast?_eq_some hlast
  have hguard : Γ.Adj P.penultimate b := by
    change Occupied Γ s(P.penultimate, b)
    rw [heNext]
    exact hnext
  have hGguard : G.Adj P.penultimate b := hΓ.1 hguard
  let Q := P.dropLast
  have hP : P = Q.append (SimpleGraph.Walk.nil.cons hGguard) := by
    simpa only [SimpleGraph.Walk.concat_eq_append] using
      (SimpleGraph.Walk.concat_dropLast hGguard).symm
  have hp : (Q.append (SimpleGraph.Walk.nil.cons hGguard)).IsPath := hP ▸ hpath
  have hQedges : Q.edges = e₀ :: (middle ++ [eₙ]) := by
    simp only [Q, SimpleGraph.Walk.edges_dropLast, hedges, ← List.cons_append]
    rw [List.dropLast_append_of_ne_nil (by simp)]
    rfl
  have hguard_ne : s(P.penultimate, b) ≠ eₙ := by
    have hn := hpath.isTrail.edges_nodup
    rw [hedges] at hn
    have hpair : [eₙ, eNext].Nodup := hn.tail.of_append_right
    simpa [heNext, ne_comm] using hpair
  have hb : b ∉ Q.support := by
    intro hb
    exact hp.disjoint_support_of_append SimpleGraph.Walk.not_nil_cons hb (by simp)
  have hQinside : InteriorEdgesContained Γ Q :=
    (hP ▸ hinterior).append_left Q _ hp
  obtain ⟨Δ, hΔ, hreach, hfilled, htarget⟩ := gap_transport_general G k Γ hΓ Q
    hpath.dropLast e₀ eₙ middle hQedges hgap hendpoint hoccupied b hguard
    hguard_ne (Or.inr hb) hQinside
  refine ⟨Δ, hΔ, hreach.mono ?_, hfilled, htarget⟩
  intro e he
  have he' : e ∈ (Q.append (SimpleGraph.Walk.nil.cons hGguard)).edgeSet := by
    rw [SimpleGraph.Walk.edgeSet_append]
    exact Or.inl he
  exact (congrArg (fun R => e ∈ R.edgeSet) hP).mpr he'

end Samc
