module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Connectivity of the SAMC state space

This independent statement describes Theorem 1.1 of the paper by
Jason Cantarella and Seth Nelson. For a finite simple connected bipartite
host graph, a spanning 2-factor whose cycles have length greater than 2k
ensures that all fully packed configurations with k nontrivial chains and
any number of rings communicate by endpoint edge swaps, for k >= 1.

The formal conclusion is connectivity by finite swap sequences. Probabilistic
irreducibility and aperiodicity of a chosen transition rule are discussed
separately in the paper and are not claims of this declaration.

The deliberate theorem hole belongs only to this independent Challenge.
Solution imports the proved theorem and does not import this file.
-/

@[expose] public section

noncomputable section

namespace Samc

open SimpleGraph

universe u
variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

/-- A spanning subgraph with degree exactly two at every vertex. -/
def IsTwoFactor (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ v, F.degree v = 2

/-- An endpoint is a vertex of degree one. -/
def Endpoint (Γ : SimpleGraph V) (v : V) : Prop := Γ.degree v = 1

/-- A spanning configuration of paths and cycles, with exactly k nontrivial
path components: all degrees are one or two, and exactly 2k are one. -/
def IsState (G : SimpleGraph V) (k : ℕ) (Γ : SimpleGraph V) : Prop :=
  Γ ≤ G ∧
  (∀ v, Γ.degree v = 1 ∨ Γ.degree v = 2) ∧
  (Finset.univ.filter (Endpoint Γ)).card = 2 * k

/-- One swap +xy-yz at endpoint x, preserving the state space. Edges are
unordered, and the equality excludes any additional changes. -/
def SwapAt (G : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V)
    (x y z : V) : Prop :=
  IsState G k Γ ∧ IsState G k Γ' ∧ Endpoint Γ x ∧
  G.Adj x y ∧ ¬ Γ.Adj x y ∧ Γ.Adj y z ∧
  Γ'.edgeSet = (Γ.edgeSet \ {s(y, z)}) ∪ {s(x, y)}

/-- Two configurations are related when some legal endpoint swap joins them. -/
def Swap (G : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V) : Prop :=
  ∃ x y z, SwapAt G k Γ Γ' x y z

/-- Every connected component of T has more than 2k vertices. Under
IsTwoFactor, these components are exactly the cycles of the factor. -/
def LongCycles (T : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ C : T.ConnectedComponent, 2 * k < Nat.card C.supp

/-- Theorem 1.1: any two states are connected by a finite sequence of swaps. -/
theorem thm_samc_connected {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (hconnected : G.Connected) (hbipartite : G.IsBipartite)
    (hfactor : IsTwoFactor G T) (hlong : LongCycles T k)
    (Γ Γ' : SimpleGraph V) (hΓ : IsState G k Γ) (hΓ' : IsState G k Γ') :
    Relation.ReflTransGen (Swap G k) Γ Γ' := by
  sorry

end Samc
