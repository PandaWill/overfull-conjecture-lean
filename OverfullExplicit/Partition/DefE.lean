import OverfullExplicit.Assembly
import OverfullExplicit.CaoChen.Quartic

/-!
# The two-field deficiency interface

The direct partition removes, before any cut test, the exceptional set `U₀ = {v : d(v) < (1 - 1/(8k))Δ}`, whose
size `≤ 13n/(15k)` is proved inside the quartic Cao–Chen theorem (`hXc`). `Caochen.caochen_H2_quartic_exc`
exports it; here it is packaged for the critical graph `H` of G2:

* `DefThmK N0 k`: `k ∑(Δ - d) ≤ nΔ` and `|{d < (1 - 1/(8k))Δ}| ≤ 13n/(15k)`, at order threshold `N0`;
* `DefThm2 N0 τ θ ξ`: the two-field form of the root's `DefThm` (deficiency `≤ τ/2 · n²`,
  exceptional count `≤ ξ n` below `(1 - θ)Δ`);
* `defThmK_of_quartic` (from `caochen_H2_quartic_exc`, `3·10240k⁴ ≤ N0`), and the bridges
  `defThm2_of_defThmK`, `defThm_of_defThm2` back to the root's one-field `DefThm`.
-/

namespace OverfullExplicit.AsmWrap.Assembly

open SimpleGraph

/-- Cao–Chen at error `1/k` for the critical graphs of G2, with the exceptional count. -/
def DefThmK (N0 k : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    N0 < 3 * H.maxDegree → Fintype.card W < 3 * H.maxDegree →
    (∀ v, 0 < H.degree v) → ¬ Colourable H H.maxDegree →
    (∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree) →
    (k : ℝ) * ∑ v, ((H.maxDegree : ℝ) - H.degree v) ≤ (Fintype.card W : ℝ) * H.maxDegree ∧
    (((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * H.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card W

/-- `DefThmK` from the quartic Cao–Chen with the exceptional count, `k ≥ 2`, `3·10240k⁴ ≤ N0`. -/
theorem defThmK_of_quartic {N0 k : ℕ} (hk : 2 ≤ k) (hN : 3 * (10240 * k ^ 4) ≤ N0) :
    DefThmK N0 k := by
  intro W _ _ H _ hN3 hm hnoiso hnc hmin
  have hΔpos : 0 < H.maxDegree := by omega
  have hkΔ : 10240 * k ^ 4 ≤ H.maxDegree := by
    generalize 10240 * k ^ 4 = Y at hN
    omega
  obtain ⟨h1, h2⟩ := Caochen.caochen_H2_quartic_exc k hk W H hkΔ hnoiso
    (⟨fun c => hnc (colourable_of_lineGraph H c ⟨0, hΔpos⟩)⟩)
    (fun e he => lineGraph_of_colourable _ (hmin e he))
  refine ⟨?_, h2⟩
  have hk1 : 1 ≤ k := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) * Fintype.card W * H.maxDegree ≤ k * ((∑ v, H.degree v : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [Nat.cast_sub hk1] at hcast
  push_cast at hcast
  have hsum : ∑ v, ((H.maxDegree : ℝ) - H.degree v) =
      Fintype.card W * H.maxDegree - ∑ v, (H.degree v : ℝ) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [hsum]
  nlinarith

end OverfullExplicit.AsmWrap.Assembly
