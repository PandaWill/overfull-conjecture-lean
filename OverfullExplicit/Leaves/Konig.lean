import Mathlib
import OverfullExplicit.Palette.T3

/-!
# Kőnig's theorem for regular bipartite multigraphs

A bipartite multigraph is a finite edge type `E` with endpoint maps `l : E → L`, `r : E → R`.
Wrapper around `Palette.T8.s3_edge_colouring` (Hall on a regularised double cover).
-/

namespace OverfullExplicit.Leaves.Konig

open Finset
open scoped Classical

/-- Same, with only a degree upper bound `d` (max degree ≤ d). -/
theorem bounded_bipartite_colouring {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
    (l : E → L) (r : E → R) (d : ℕ)
    (hl : ∀ x, (univ.filter fun e => l e = x).card ≤ d)
    (hr : ∀ y, (univ.filter fun e => r e = y).card ≤ d) :
    ∃ col : E → Fin d, (∀ x, Set.InjOn col {e | l e = x}) ∧ (∀ y, Set.InjOn col {e | r e = y}) := by

  obtain ⟨col, hcol⟩ := OverfullExplicit.Palette.T8.s3_edge_colouring l r d
    (fun x => hl x) (fun y => hr y)
  refine ⟨col, fun x e he e' he' hc => ?_, fun y e he e' he' hc => ?_⟩
  · by_contra hne
    exact (hcol e e' hne hc).1 (he.trans he'.symm)
  · by_contra hne
    exact (hcol e e' hne hc).2 (he.trans he'.symm)

end OverfullExplicit.Leaves.Konig
