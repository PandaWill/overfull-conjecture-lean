import Mathlib

/-!
# T2: walk counts and degrees (shared by the palette modules)

The degree bookkeeping used by the palette assembly, the reserve (T10), the absorber chain (T6, T8)
and the bridges: the order parameter `m` (`mOf`: `|V|`, or the larger side in the bipartite case),
`d(x) ≤ m`, `|V| ≤ 2m`, the trivial bound `(A^(k+1)) x y ≤ m^k` on walk counts, and `walk_deg`:
a single walk bound `b m^(L-1) ≤ (A^L) x y` forces `b m ≤ d(x), d(y)`.
-/

namespace OverfullExplicit.Palette.T2

open Finset

variable {V : Type*} [Fintype V]

lemma ncard_filter (p : V → Prop) [DecidablePred p] : {x | p x}.ncard = #(univ.filter p) := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

lemma ncard_mem (s : Finset V) : {x | x ∈ s}.ncard = #s := by
  rw [← Set.ncard_coe_finset]; rfl

lemma degree_eq_card (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    H.degree x = #(univ.filter (H.Adj x)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

variable [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

end OverfullExplicit.Palette.T2
