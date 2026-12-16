import Mathlib

/-!
# The palette Props (H1, H2, H3, H4, PaletteThmPoly, PaletteThm)

The prescribed-palette theorem `PaletteThm` and the four leaf statements it is assembled from
(`Palette.Assembly`: `Pal.main : H1 → H2 → H3 → H4 → PaletteThm`).  H1 is proved in
`Palette.BridgeH1` (from the absorber T8), H2 is `Palette.T9.t9_site_const`, H3 and H4 are proved in
`Palette.Bridges` (from T10 and T11).
-/

namespace OverfullExplicit.Palette.Bridges

namespace OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

-- T8 absorber (CFS Lemma 5.3): every sparse D in G+ has a sparse balanced R in G+ - E(D)
-- such that R + J is a union of edge-disjoint allowed triangles for every balanced J in D.

end OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

end OverfullExplicit.Palette.Bridges

/-!
## The cut interface

The palette graph is seen in its *bipartite cover*: the vertex set `CovW bip side ⊆ V × Bool`
is all of `V × Bool` in the ordinary case (the double cover) and the copy `{(v, side v)}` in the
bipartite case; `(u, a) ~ (v, b)` iff `H.Adj u v ∧ a ≠ b`.  This is the cell of
`Partition.cell_expander` (`cellA`, `cellW`, side `Prod.snd`).
-/

namespace OverfullExplicit.Palette.Cut

open Finset

variable {V : Type} [Fintype V]

/-- the vertex set of the bipartite cover -/
def CovW (bip : Bool) (side : V → Bool) : Finset (V × Bool) :=
  open Classical in Finset.univ.filter fun p => bip = true → p.2 = side p.1

/-- adjacency of the cover -/
def CovAdj (H : SimpleGraph V) (p q : V × Bool) : Prop := H.Adj p.1 q.1 ∧ p.2 ≠ q.2

/-- number of cover edges from `X` to `Y` -/
noncomputable def eC (H : SimpleGraph V) (X Y : Finset (V × Bool)) : ℕ :=
  open Classical in ((X ×ˢ Y).filter fun pq => CovAdj H pq.1 pq.2).card

open Classical in
/-- the edge-expansion form: `e(X, W∖X) ≥ κ min(|X|, |W∖X|)` -/
def ExpCut (H : SimpleGraph V) (bip : Bool) (side : V → Bool) (κ : ℝ) : Prop :=
  ∀ X ⊆ CovW bip side, κ * min (X.card : ℝ) ((CovW bip side \ X).card : ℝ) ≤
    eC H X (CovW bip side \ X)

/-! ## The asymmetric interface

Two separate tolerances: the per-vertex deficiency `Δ - |P v| ≤ Δ/128` and the per-side
per-colour missing count `≤ t m / 4096`.  The thresholds are parameters (`N`: `2^N ≤ m`;
`ℓ`: `t ≥ 2^-ℓ`) so that the numerics can be tightened without touching the statements. -/

end OverfullExplicit.Palette.Cut
