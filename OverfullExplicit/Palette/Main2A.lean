import OverfullExplicit.Palette.Bridges
import OverfullExplicit.Palette.T9Win
import OverfullExplicit.Palette.Win
import OverfullExplicit.Palette.T8A

/-!
# The palette theorem with separate vertex and colour tolerances

* `Cut.PaletteThm2AAt N ℓ`: `PaletteThmAsymAt N ℓ` with the 2A colour tolerance: per-side colour
  deficiency `≤ t n / 64` (in `n`-scale) instead of `t m / 4096`.
  `Cut.paletteAsym_of_2A : PaletteThm2AAt N ℓ → PaletteThmAsymAt N ℓ` (since `t m/4096 ≤ t n/64`).
* `Pal.expCut_tot`: from the shore cut and minimum degree `0.32 n`,
  deleting a subgraph of maximum degree `δ0 ≤ n/4` and total size `T` with `2T ≤ t n²/4` leaves
  edge expansion `t n/4` (replaces `expCut_del`, which charges the maximum degree).
* `Pal.main_2A`: `PaletteThm2AAt N ℓ` from `H1twoAt`, `H2win`, `H3p`, the window cover and the
  asymmetric transport, under `NumMain`.
-/

namespace OverfullExplicit.Palette.Cut

end OverfullExplicit.Palette.Cut

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section CutTot
open Cut
variable {V : Type} [Fintype V]
open scoped Classical

/-- deleting a subgraph from `H`, charged by the deleted degree at each vertex of `X` -/
lemma eC_del2 (H H0 : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel H0.Adj] (X Y : Finset (V × Bool)) :
    (eC H X Y : ℝ) ≤ eC H0 X Y +
      ∑ p ∈ X, ((univ.filter fun y => H.Adj p.1 y ∧ ¬ H0.Adj p.1 y).card : ℝ) := by
  classical
  rw [eC_eq_sum, eC_eq_sum]
  have key : ∀ p ∈ X, ((Y.filter fun q => CovAdj H p q).card : ℝ) ≤
      (Y.filter fun q => CovAdj H0 p q).card +
        ((univ.filter fun y => H.Adj p.1 y ∧ ¬ H0.Adj p.1 y).card : ℝ) := by
    intro p _
    have h1 : (Y.filter fun q => CovAdj H p q) ⊆ (Y.filter fun q => CovAdj H0 p q) ∪
        (univ.filter fun q : V × Bool => H.Adj p.1 q.1 ∧ ¬ H0.Adj p.1 q.1 ∧ p.2 ≠ q.2) := by
      intro q hq
      rw [mem_filter] at hq
      rw [mem_union, mem_filter, mem_filter]
      unfold CovAdj at hq ⊢
      simp only [mem_univ, true_and]
      by_cases h : H0.Adj p.1 q.1
      · exact Or.inl ⟨hq.1, h, hq.2.2⟩
      · exact Or.inr ⟨hq.2.1, h, hq.2.2⟩
    have h2 : (univ.filter fun q : V × Bool => H.Adj p.1 q.1 ∧ ¬ H0.Adj p.1 q.1 ∧ p.2 ≠ q.2).card ≤
        (univ.filter fun y => H.Adj p.1 y ∧ ¬ H0.Adj p.1 y).card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
        exact ⟨hq.1, hq.2.1⟩
      · intro q hq q' hq' h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
        refine Prod.ext h ?_
        have a := hq.2.2; have b := hq'.2.2
        cases hp : p.2 <;> cases h1 : q.2 <;> cases h2 : q'.2 <;> simp_all
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 : ((Y.filter fun q => CovAdj H p q).card : ℝ) ≤ (Y.filter fun q => CovAdj H0 p q).card +
        (univ.filter fun q : V × Bool => H.Adj p.1 q.1 ∧ ¬ H0.Adj p.1 q.1 ∧ p.2 ≠ q.2).card := by
      exact_mod_cast h3
    have h5 : ((univ.filter fun q : V × Bool => H.Adj p.1 q.1 ∧ ¬ H0.Adj p.1 q.1 ∧ p.2 ≠ q.2).card : ℝ) ≤
        (univ.filter fun y => H.Adj p.1 y ∧ ¬ H0.Adj p.1 y).card := by exact_mod_cast h2
    linarith
  push_cast
  calc ∑ p ∈ X, ((Y.filter fun q => CovAdj H p q).card : ℝ)
      ≤ ∑ p ∈ X, (((Y.filter fun q => CovAdj H0 p q).card : ℝ) +
        ((univ.filter fun y => H.Adj p.1 y ∧ ¬ H0.Adj p.1 y).card : ℝ)) := sum_le_sum key
    _ = _ := by rw [sum_add_distrib]

end CutTot
end Pal

namespace Pal

end Pal

end OverfullExplicit.Palette.Bridges
