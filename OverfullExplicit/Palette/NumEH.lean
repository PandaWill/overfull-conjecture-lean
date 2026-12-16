import OverfullExplicit.Palette.MainEH
import OverfullExplicit.Palette.NumEB

/-!
# The packing reserve's numerics: `p = K x^{3/2}/√Δ` (`x = ln Δ`)

`pH K Δ = (K/640) pE Δ = K x √(x/Δ)`, so `pH² Δ = K² x³`.
* `gDH = 4pΔ` (reserve degree), `gWH = 1.005 pΔ` (restricted windows),
  `θH = (1-2δ-γ)Δp²(1-34p) - p²Δ/1000` (coverage, `ε = 1/1000`),
  `nAH = (4/3)(4.5 + .01)pΔ²` (arc count: four arcs per triangle).
* `hcov_H`: T12's window condition `16 WbG(Δ, gWH, 16Δ²) ≤ θH` for `x ≥ 66` under one
  numeric condition on `(K, κm)`, `κm ≤ 1 - 2δ - γ`; it holds at `(128, 99/100)` and `(180, 71/100)`.
* `resNumH`: `ResNumH` at `pH K`, `100 ≤ K ≤ 640`, `Δ ≥ 2^96`.
* `numE_of_fracH`, `palE_of_absEBnH`: the branch palette from the glue's `AbsEBn … gDH nAH …`.
-/

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section NumEH
open Cut

/-- the packing reserve's packing probability `K x √(x/Δ)` -/
noncomputable def pH (K : ℝ) (Δ : ℕ) : ℝ := K / 640 * pE Δ
/-- the reserve degree `4pΔ` -/
noncomputable def gDH (K : ℝ) (Δ : ℕ) : ℝ := 4 * pH K Δ * Δ
/-- the restricted window bound `1.005 pΔ` -/
noncomputable def gWH (K : ℝ) (Δ : ℕ) : ℝ := 201 / 200 * pH K Δ * Δ
/-- the coverage `(1-2δ-γ)Δp²(1-34p) - p²Δ/1000` -/
noncomputable def θH (K δ γ : ℝ) (Δ : ℕ) : ℝ :=
  (1 - 2 * δ - γ) * Δ * pH K Δ ^ 2 * (1 - 34 * pH K Δ) - 1 / 1000 * pH K Δ ^ 2 * Δ
/-- the arc count `(4/3)(4.5 pΔ² + pΔ²/100)` -/
noncomputable def nAH (K : ℝ) (Δ : ℕ) : ℝ :=
  4 / 3 * (pH K Δ * (9 / 2 * (Δ : ℝ) ^ 2) + pH K Δ * (Δ : ℝ) ^ 2 / 100)

lemma pH_sq_mul {K : ℝ} {Δ : ℕ} (hx : 0 ≤ Real.log Δ) (hΔ : 0 < Δ) :
    pH K Δ ^ 2 * Δ = K ^ 2 * Real.log Δ ^ 3 := by
  have e := pE_sq_mul hx hΔ
  unfold pH
  have : (K / 640 * pE Δ) ^ 2 * Δ = K ^ 2 / 409600 * (pE Δ ^ 2 * Δ) := by ring
  rw [this, e]; ring

lemma pE_pos {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) : 0 < pE Δ := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hx := log_ge hΔ
  have hx0 : 0 < Real.log Δ := by push_cast at hx; linarith
  unfold pE
  have : 0 < Real.sqrt (Real.log Δ / Δ) := Real.sqrt_pos.mpr (div_pos hx0 hΔr)
  positivity

lemma pH_le {K : ℝ} {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) (hK0 : 0 ≤ K) (hK : K ≤ 640) : pH K Δ ≤ 1 / 2 ^ 26 := by
  have h1 := pE_le_96 hΔ
  have h0 := (pE_pos hΔ).le
  unfold pH
  have : K / 640 * pE Δ ≤ 1 * pE Δ := mul_le_mul_of_nonneg_right (by rw [div_le_one (by norm_num)]; exact hK) h0
  linarith

end NumEH
end Pal
end OverfullExplicit.Palette.Bridges
