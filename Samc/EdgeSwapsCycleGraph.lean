module

public import Samc.EdgeSwapsTransfer

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] in
/-- A host walk projects to reachability in H, omitting steps inside a
single F-cycle. This proves the connectivity observation before Lemma 2.7. -/
lemma cycleGraph_reachable_of_walk {G F : SimpleGraph V} {a b : V} (P : G.Walk a b) :
    (cycleGraph G F).Reachable (F.connectedComponentMk a) (F.connectedComponentMk b) := by
  induction P with
  | nil => exact .refl _
  | @cons a b c hab P ih =>
    by_cases heq : F.connectedComponentMk a = F.connectedComponentMk b
    · exact heq ▸ ih
    · have hadj : (cycleGraph G F).Adj (F.connectedComponentMk a) (F.connectedComponentMk b) :=
        ⟨heq, a, rfl, b, rfl, hab⟩
      exact hadj.reachable.trans ih

omit [Fintype V] in
/-- The graph H of F-cycles is connected whenever the host is connected. -/
lemma cycleGraph_connected {G F : SimpleGraph V} (hG : G.Connected) :
    (cycleGraph G F).Connected := by
  let : Nonempty V := hG.nonempty
  refine ⟨?_⟩
  intro C C'
  obtain ⟨a, rfl⟩ := C.exists_rep
  obtain ⟨b, rfl⟩ := C'.exists_rep
  obtain ⟨P⟩ := hG a b
  exact cycleGraph_reachable_of_walk P

/-- The global bound |V| > 2k supplies a degree-two vertex, and therefore an
unstuck F-cycle, exactly as used in the stuck-cycle case of Lemma 2.7. -/
lemma exists_unstuck_cycle {G F Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) (hroom : 2 * k < Fintype.card V) :
    ∃ C : F.ConnectedComponent, Unstuck G F k Γ C := by
  have hex : ∃ v, ¬ Endpoint Γ v := by
    by_contra! h
    have hc := hΓ.2.2
    simp only [Finset.filter_true_of_mem (fun v _ => h v), Finset.card_univ] at hc
    omega
  obtain ⟨v, hv⟩ := hex
  exact ⟨F.connectedComponentMk v, fun h => hv (h v rfl)⟩

/-- Positive k supplies an F-cycle with a gap, the endpoint of the path
in H used in the final case of Lemma 2.7. -/
lemma exists_gap_cycle {G F : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hF : IsTwoFactor G F) {D : Finset (Sym2 V)} (hD : IsGapSet G F k D) :
    ∃ C : F.ConnectedComponent, ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D) e := by
  have hpos : 0 < D.card := by rw [hD.2.1]; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have heF := hD.1 he
  induction e using Sym2.inductionOn with
  | _ a b =>
    refine ⟨F.connectedComponentMk a, s(a, b), cycleEdge_of_adj _ rfl heF, hF.1 heF, ?_⟩
    simp [Occupied, removeEdges, SimpleGraph.edgeSet_deleteEdges, he]

end Samc
