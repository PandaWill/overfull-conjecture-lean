import OverfullExplicit

/-!
# Statements of the main results

This file restates, in a self-contained way, the definitions and the headline theorems of the
library, so that a reader can check *what* is proved without reading the library itself.  Every
theorem below is closed by `exact` with the corresponding library theorem, and the axioms each one
depends on are printed at the end.

Check it with

    lake env lean Statements.lean

The expected output is, for every `#print axioms` line,
`'…' depends on axioms: [propext, Classical.choice, Quot.sound]`.

Conventions (all from Mathlib): `G.maxDegree` is the maximum degree `Δ(G)` of a finite simple
graph; `G.lineGraph.Coloring (Fin d)` is a proper edge colouring of `G` with `d` colours;
`G.lineGraph.chromaticNumber` is the chromatic index `χ'(G)`; a `G.Subgraph` `S` has vertex set
`S.verts` and edge set `S.edgeSet`, and `S.coe` is `S` as a simple graph on its own vertex type.
-/

namespace OverfullStatements

open SimpleGraph

/-! ## Definitions -/

open Classical in
/-- The maximum degree of a subgraph, viewed as a simple graph on its own vertex set. -/
noncomputable def subMaxDegree {V : Type} [Fintype V] {G : SimpleGraph V} (S : G.Subgraph) : ℕ :=
  S.coe.maxDegree

/-- `S` is overfull: `|E(S)| > Δ(S) · ⌊|V(S)| / 2⌋`. -/
def IsOverfull {V : Type} [Fintype V] {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  S.edgeSet.ncard > subMaxDegree S * (S.verts.ncard / 2)

/-- `G` is class 2: its chromatic index (the chromatic number of its line graph) is `Δ(G) + 1`. -/
def IsClassTwo {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.lineGraph.chromaticNumber = ((G.maxDegree + 1 : ℕ) : ℕ∞)

/-- `G` has a 1-factorization: its edge set is a disjoint union of perfect matchings. -/
def IsOneFactorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (ι : Type) (M : ι → G.Subgraph),
    (∀ i, (M i).IsPerfectMatching) ∧
    (∀ i j, i ≠ j → Disjoint (M i).edgeSet (M j).edgeSet) ∧
    ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

/-! ## The Overfull Conjecture for `n ≥ 2^99` and `Δ > n/3`

If a graph `G` on `n ≥ 2^99` vertices with `Δ(G) > n/3` is class 2, then it contains an overfull
subgraph `S` with `Δ(S) = Δ(G)`. -/

/-- The Overfull Conjecture for graphs on at least `2^99` vertices with `Δ > n/3`. -/
theorem overfull_conjecture_large :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 ^ 99 ≤ Fintype.card V → (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
        IsClassTwo G → ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  exact OverfullExplicit.SiteFormOF.site_forward_99

/-- The same statement in the form of the underlying library theorem. -/
theorem overfull_explicit_99 (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ^ 99 ≤ Fintype.card V) (hdeg : (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3)
    (h2 : IsClassTwo G) : ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree := by
  exact OverfullExplicit.FinalE99.overfull_explicit_99 V G hn hdeg h2

/-! ## The 1-Factorization Conjecture for `2n ≥ 2^94`

A `k`-regular graph on `2n` vertices with `k ≥ n` if `n` is odd and `k ≥ n - 1` if `n` is even
(that is, `k ≥ 2⌈n/2⌉ - 1`) has a 1-factorization, provided `2n ≥ 2^94`. -/

/-- The 1-Factorization Conjecture for graphs on `2n ≥ 2^94` vertices. -/
theorem one_factorization_conjecture_large :
    ∀ n k : ℕ, ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) → 2 ^ 94 ≤ 2 * n →
      ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
        G.IsRegularOfDegree k → IsOneFactorable G := by
  exact OverfullExplicit.SiteForm1F.site_main_94

/-- The underlying library theorem: such a graph is `d`-edge-colourable (class 1), where
`2 * ((n + 1) / 2) - 1 = 2⌈n/2⌉ - 1`. -/
theorem one_factorization_94 (n d : ℕ) (hd : 2 * ((n + 1) / 2) - 1 ≤ d) (hN : 2 ^ 94 ≤ 2 * n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    Nonempty (G.lineGraph.Coloring (Fin d)) := by
  exact OverfullExplicit.Palette.AbsGlue.DN.one_factorization_94 n d hd hN G hG

end OverfullStatements

/-! ## Axioms -/

#print axioms OverfullStatements.overfull_conjecture_large
#print axioms OverfullStatements.overfull_explicit_99
#print axioms OverfullStatements.one_factorization_conjecture_large
#print axioms OverfullStatements.one_factorization_94
#print axioms OverfullExplicit.SiteFormOF.site_forward_99
#print axioms OverfullExplicit.FinalE99.overfull_explicit_99
#print axioms OverfullExplicit.SiteForm1F.site_main_94
#print axioms OverfullExplicit.Palette.AbsGlue.DN.one_factorization_94
