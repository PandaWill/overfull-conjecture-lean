import OverfullExplicit.Palette.MainE

/-!
# The palette numerics that do not depend on the absorber

Sampling probability `pE Δ = 640 x √(x/Δ)` with `x = ln Δ` (so `pE Δ · Δ · aG Δ = 4480 x²` and
`pE² Δ = 409600 x³`), tail parameters `ε_d = ε_c = ε_s = 1/10`, exponent `η = 2x + 6`, cap
`⌈8 pE Δ⌉`. Then for `Δ ≥ 2^103`:

* `resNum_E`: `ResNum Δ δ γ (gDE Δ) (g0E Δ) (θE δ γ Δ)` whenever `δ, γ ≥ 0`, `1 - 2δ - γ ≥ 71/100`;
* `hcov_E`: the T12 window condition `16 WbG(Δ, g0, 16Δ²) ≤ θ` (G2 at this `p`);
* `gDE_le`: the reserve degree `gDE Δ ≤ Δ/2^20` (`≤ Δ/2^24` for `Δ ≥ 2^121`).

Analytic inputs: `Δ = e^x ≥ x^40/40!`, so `x³/Δ ≤ 40!/x^37`; `x ≥ 103 ln 2 > 71`;
`e^{1/50} ≤ 50/49`, `e^{1/100} ≤ 100/99`; `ΛG Δ ≤ x/2`; `ln(4(16Δ²+1)) ≤ 3x`.
-/

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section NumEB

/-- the sampling probability `640 x √(x/Δ)`, `x = ln Δ` -/
noncomputable def pE (Δ : ℕ) : ℝ := 640 * Real.log Δ * Real.sqrt (Real.log Δ / Δ)

/-- basic facts at `Δ ≥ 2^K`, `x = ln Δ ≥ K ln 2` -/
lemma log_ge {Δ K : ℕ} (hΔ : 2 ^ K ≤ Δ) : (K : ℝ) * 0.6931471803 ≤ Real.log Δ := by
  have h1 : ((2 : ℝ) ^ K) ≤ Δ := by exact_mod_cast hΔ
  have h2 : Real.log ((2 : ℝ) ^ K) ≤ Real.log Δ := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have := Real.log_two_gt_d9
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  nlinarith

/-- `s² = x/Δ` -/
lemma sq_s {Δ : ℕ} (hx : 0 ≤ Real.log Δ) (hΔ : 0 < Δ) :
    Real.sqrt (Real.log Δ / Δ) ^ 2 = Real.log Δ / Δ :=
  Real.sq_sqrt (div_nonneg hx (Nat.cast_nonneg _))

/-- `pE² Δ = 409600 x³` -/
lemma pE_sq_mul {Δ : ℕ} (hx : 0 ≤ Real.log Δ) (hΔ : 0 < Δ) :
    pE Δ ^ 2 * Δ = 409600 * Real.log Δ ^ 3 := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  unfold pE
  rw [mul_pow, mul_pow, sq_s hx hΔ]
  field_simp
  ring

lemma pE_nonneg (Δ : ℕ) (hx : 0 ≤ Real.log Δ) : 0 ≤ pE Δ := by
  unfold pE; positivity

/-- `pE² ≤ 409600·60!/x0^57` -/
lemma pE_sq_le60 {Δ : ℕ} (hΔ : 0 < Δ) {x0 : ℝ} (hx0 : 0 < x0) (hx : x0 ≤ Real.log Δ) :
    pE Δ ^ 2 ≤ 409600 * (Nat.factorial 60 : ℝ) / x0 ^ 57 := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  set x := Real.log Δ with hxdef
  have hx0' : 0 < x := lt_of_lt_of_le hx0 hx
  have h60 := Real.pow_div_factorial_le_exp x hx0'.le 60
  rw [hxdef, Real.exp_log hΔr, ← hxdef] at h60
  have e := pE_sq_mul hx0'.le hΔ
  have hF : (0 : ℝ) < Nat.factorial 60 := by exact_mod_cast Nat.factorial_pos 60
  have hp : pE Δ ^ 2 = 409600 * x ^ 3 / Δ := by rw [eq_div_iff hΔr.ne']; exact e
  rw [hp, div_le_div_iff₀ hΔr (by positivity)]
  have h1 : x0 ^ 57 ≤ x ^ 57 := pow_le_pow_left₀ hx0.le hx 57
  have h2 : x ^ 3 * x0 ^ 57 ≤ x ^ 60 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ 3)
    calc x ^ 3 * x0 ^ 57 ≤ x ^ 3 * x ^ 57 := this
      _ = x ^ 60 := by ring
  have h3 : x ^ 60 ≤ (Nat.factorial 60 : ℝ) * Δ := by
    rw [div_le_iff₀ hF] at h60; linarith
  nlinarith

/-- `e^y ≤ 1/(1-y)` for `y < 1` -/
lemma exp_le_inv {y : ℝ} (hy : y < 1) : Real.exp y ≤ 1 / (1 - y) := by
  have h := Real.add_one_le_exp (-y)
  rw [Real.exp_neg] at h
  have hpos := Real.exp_pos y
  rw [le_div_iff₀ (by linarith)]
  have : (1 - y) ≤ (Real.exp y)⁻¹ := by linarith
  calc Real.exp y * (1 - y) ≤ Real.exp y * (Real.exp y)⁻¹ :=
        mul_le_mul_of_nonneg_left this hpos.le

    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- `pE ≤ 2^-26` at `Δ ≥ 2^96` (`x ≥ 66`, `n = 60`) -/
lemma pE_le_96 {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) : pE Δ ≤ 1 / 2 ^ 26 := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hx := log_ge hΔ
  have hx66 : (66 : ℝ) ≤ Real.log Δ := by push_cast at hx; linarith
  have h := pE_sq_le60 hΔ0 (by norm_num : (0 : ℝ) < 66) hx66
  have hb : 409600 * (Nat.factorial 60 : ℝ) / 66 ^ 57 ≤ (1 / 2 ^ 26) ^ 2 := by
    norm_num [Nat.factorial]
  have hp0 := pE_nonneg Δ (by linarith)
  nlinarith

/-- `(ln Δ)³/Δ` is decreasing beyond `ln Δ₀ ≥ 3`: `(1 + u/L₀)³ ≤ e^{3u/L₀} ≤ e^u` -/
lemma cube_div_anti {Δ0 Δ : ℝ} (h0 : 0 < Δ0) (hle : Δ0 ≤ Δ) (hL : 3 ≤ Real.log Δ0) :
    Real.log Δ ^ 3 / Δ ≤ Real.log Δ0 ^ 3 / Δ0 := by
  have hΔ : 0 < Δ := lt_of_lt_of_le h0 hle
  set L0 := Real.log Δ0 with hL0
  set u := Real.log (Δ / Δ0) with hu
  have hu0 : 0 ≤ u := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hlog : Real.log Δ = L0 + u := by
    rw [hu, Real.log_div hΔ.ne' h0.ne']; ring
  have ht : Real.exp u = Δ / Δ0 := by rw [hu, Real.exp_log (by positivity)]
  have hL0pos : 0 < L0 := by linarith
  -- `L0 + u ≤ L0 e^{u/L0}`
  have h1 : L0 + u ≤ L0 * Real.exp (u / L0) := by
    have := Real.add_one_le_exp (u / L0)
    have e : L0 * (u / L0 + 1) = L0 + u := by field_simp; ring
    nlinarith
  have h2 : (L0 + u) ^ 3 ≤ L0 ^ 3 * Real.exp (u / L0) ^ 3 := by
    have hp : 0 ≤ L0 + u := by linarith
    calc (L0 + u) ^ 3 ≤ (L0 * Real.exp (u / L0)) ^ 3 := pow_le_pow_left₀ hp h1 3
      _ = L0 ^ 3 * Real.exp (u / L0) ^ 3 := by ring
  have h3 : Real.exp (u / L0) ^ 3 ≤ Real.exp u := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (3 : ℝ) * (u / L0) = u * (3 / L0) := by ring
    push_cast
    rw [this]
    have h3L : 3 / L0 ≤ 1 := by rw [div_le_one hL0pos]; linarith
    nlinarith
  rw [hlog, div_le_div_iff₀ hΔ h0]
  have h4 : (L0 + u) ^ 3 ≤ L0 ^ 3 * (Δ / Δ0) := by
    rw [← ht]; nlinarith [pow_pos hL0pos 3]
  rw [mul_div_assoc'] at h4
  rw [le_div_iff₀ h0] at h4
  linarith

/-- `pE² ≤ 409600 (K·0.6931471808)³ / 2^K` for `Δ ≥ 2^K`, `K ≥ 5` (the monotone bound) -/
lemma pE_sq_le_mono {Δ K : ℕ} (hK : 5 ≤ K) (hΔ : 2 ^ K ≤ Δ) :
    pE Δ ^ 2 ≤ 409600 * ((K : ℝ) * 0.6931471808) ^ 3 / 2 ^ K := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hx := log_ge hΔ
  have hx0 : 0 ≤ Real.log Δ := by
    have : (0 : ℝ) ≤ (K : ℝ) * 0.6931471803 := by positivity
    linarith
  have e := pE_sq_mul hx0 hΔ0
  have hp : pE Δ ^ 2 = 409600 * (Real.log Δ ^ 3 / Δ) := by
    rw [mul_div_assoc', eq_div_iff hΔr.ne']; exact e
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have hle : (2 : ℝ) ^ K ≤ Δ := by exact_mod_cast hΔ
  have hL : Real.log ((2 : ℝ) ^ K) = K * Real.log 2 := by rw [Real.log_pow]
  have hL3 : 3 ≤ Real.log ((2 : ℝ) ^ K) := by
    rw [hL]
    have := Real.log_two_gt_d9
    have hK' : (5 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  have hm := cube_div_anti h2K hle hL3
  have hLu : Real.log ((2 : ℝ) ^ K) ≤ K * 0.6931471808 := by
    rw [hL]; have := Real.log_two_lt_d9
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  have hL0 : 0 ≤ Real.log ((2 : ℝ) ^ K) := by linarith
  have hc : Real.log ((2 : ℝ) ^ K) ^ 3 ≤ ((K : ℝ) * 0.6931471808) ^ 3 := pow_le_pow_left₀ hL0 hLu 3
  rw [hp, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact hm.trans (div_le_div_of_nonneg_right hc h2K.le)

/-- `pE` bound from the monotone estimate at `Δ ≥ 2^K` -/
lemma pE_le_of_sq {Δ K : ℕ} (hK : 5 ≤ K) (hΔ : 2 ^ K ≤ Δ) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : 409600 * ((K : ℝ) * 0.6931471808) ^ 3 / 2 ^ K ≤ b ^ 2) : pE Δ ≤ b := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hx := log_ge hΔ
  have hp0 := pE_nonneg Δ (by
    have : (0 : ℝ) ≤ (K : ℝ) * 0.6931471803 := by positivity
    linarith)
  have hsq := pE_sq_le_mono hK hΔ
  nlinarith

end NumEB
end Pal
end OverfullExplicit.Palette.Bridges
