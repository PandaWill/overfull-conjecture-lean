import OverfullExplicit.Palette.NumEH
import OverfullExplicit.Palette.MainEHD

/-!
# The packing reserve's numerics at a log floor `x₀`

`NumEH` hard-codes `Δ ≥ 2^96` (`x ≥ 66`, `pE ≤ 2^-26`, the `4356 = 66²` of `resNumH`).  Here the same
statements hold at any `Δ ≥ 2^N`, `N ≥ 80`, under a floor `x₀ ≤ N·0.6931471803 ≤ ln Δ` with
`x₀ ≥ 51` and `pE(2^N) ≤ 2^-26` (by the monotone bound `pE_le_of_sq`):
* `θH_gex`, `hcov_Hx` (T12's window condition, `hKn` at `x₀`), `resNumHx`, `numE_of_fracHx`,
  `palE_of_absEBnHx`;
* dense cells: `nAHD K Δ = (4/3)(pH·(3/2)(2Δ+2)Δ + pH Δ²/100)`, `resNumHDx`, `palED_of_absEBnHDx`.
(`x₀ = 64` at `N = 93`, `x = 64.463`; `x₀ = 63` at `N = 92`, `x = 63.770`.)
-/

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section NumEHD
open Cut

/-- the packing reserve's arc count for dense cells: `(4/3)(p·(3/2)(2Δ+2)Δ + pΔ²/100)` -/
noncomputable def nAHD (K : ℝ) (Δ : ℕ) : ℝ :=
  4 / 3 * (pH K Δ * (3 / 2 * (2 * Δ + 2) * Δ) + pH K Δ * (Δ : ℝ) ^ 2 / 100)

lemma pE_posx {Δ : ℕ} (hΔ : 2 ^ 80 ≤ Δ) {x₀ : ℝ} (hx : x₀ ≤ Real.log Δ) (hx1 : 1 ≤ x₀) : 0 < pE Δ := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hx0 : 0 < Real.log Δ := by linarith
  unfold pE
  have : 0 < Real.sqrt (Real.log Δ / Δ) := Real.sqrt_pos.mpr (div_pos hx0 hΔr)
  positivity

lemma pH_lex {K : ℝ} {Δ : ℕ} (hΔ : 2 ^ 80 ≤ Δ) {x₀ : ℝ} (hx : x₀ ≤ Real.log Δ) (hx1 : 1 ≤ x₀)
    (hp : pE Δ ≤ 1 / 2 ^ 26) (hK0 : 0 ≤ K) (hK : K ≤ 640) : pH K Δ ≤ 1 / 2 ^ 26 := by
  have h0 := (pE_posx hΔ hx hx1).le
  unfold pH
  have : K / 640 * pE Δ ≤ 1 * pE Δ := mul_le_mul_of_nonneg_right (by rw [div_le_one (by norm_num)]; exact hK) h0
  linarith

lemma θH_gex {Δ : ℕ} (hΔ : 2 ^ 80 ≤ Δ) {x₀ : ℝ} (hx : x₀ ≤ Real.log Δ) (hx1 : 1 ≤ x₀)
    (hp : pE Δ ≤ 1 / 2 ^ 26) {K κm δ γ : ℝ} (hK0 : 0 < K) (hK640 : K ≤ 640)
    (hκ : κm ≤ 1 - 2 * δ - γ) (hκm1 : κm ≤ 1) :
    K ^ 2 * Real.log Δ ^ 3 * (κm - 1 / 1000 - 34 / 2 ^ 26) ≤ θH K δ γ Δ := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  set x := Real.log (Δ : ℝ) with hxdef
  have hx0 : 0 ≤ x := by linarith
  have hp0 : 0 ≤ pH K Δ := by unfold pH; have := (pE_posx hΔ hx hx1).le; positivity
  have hp1 := pH_lex hΔ hx hx1 hp hK0.le hK640
  have hsq := pH_sq_mul (K := K) hx0 hΔ0
  rw [← hxdef] at hsq
  unfold θH
  have e : (1 - 2 * δ - γ) * Δ * pH K Δ ^ 2 * (1 - 34 * pH K Δ) - 1 / 1000 * pH K Δ ^ 2 * Δ =
      (pH K Δ ^ 2 * Δ) * ((1 - 2 * δ - γ) * (1 - 34 * pH K Δ) - 1 / 1000) := by ring
  rw [e, hsq]
  have h34 : 0 ≤ 1 - 34 * pH K Δ := by
    have : (34 : ℝ) * (1 / 2 ^ 26) ≤ 1 := by norm_num
    linarith
  have k1 : κm * (1 - 34 * pH K Δ) ≤ (1 - 2 * δ - γ) * (1 - 34 * pH K Δ) :=
    mul_le_mul_of_nonneg_right hκ h34
  have k2 : κm - 34 / 2 ^ 26 ≤ κm * (1 - 34 * pH K Δ) := by
    have : κm * (34 * pH K Δ) ≤ 34 / 2 ^ 26 := by
      have : κm * (34 * pH K Δ) ≤ 1 * (34 * (1 / 2 ^ 26)) :=
        mul_le_mul hκm1 (by linarith) (by positivity) (by norm_num)
      linarith
    linarith
  have hK2 : 0 ≤ K ^ 2 * x ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hK2

set_option maxHeartbeats 4000000 in
/-- **T12's window condition for the packing reserve** at a log floor `x ≥ x₀` (as `hcov_H`, which is `x₀ = 66`) -/
theorem hcov_Hx {Δ : ℕ} (hΔ : 2 ^ 80 ≤ Δ) {x₀ : ℝ} (hx : x₀ ≤ Real.log Δ) (hx1 : 1 ≤ x₀)
    (hp : pE Δ ≤ 1 / 2 ^ 26) {K κm δ γ : ℝ} (hK0 : 0 < K) (hK640 : K ≤ 640)
    (hκ : κm ≤ 1 - 2 * δ - γ) (hκm0 : 0 ≤ κm) (hκm1 : κm ≤ 1)
    (hnum : 16 * 50 * (1407 / 200 * K) * (501 / 100 * (1 / 49)) + 4800 / x₀ + 16 / x₀ ^ 2 ≤
      x₀ * (K ^ 2 * (κm - 1 / 1000 - 34 / 2 ^ 26) -
        16 * 50 * (1407 / 200 * K) * (4 * (100 / 99) * (1 / 99) / 2))) :
    16 * T9G.WbG (Δ : ℝ) (gWH K Δ) (16 * (Δ : ℝ) ^ 2) ≤ θH K δ γ Δ := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hΔbig : (2 : ℝ) ^ 80 ≤ Δ := by exact_mod_cast hΔ
  set x := Real.log (Δ : ℝ) with hxdef
  have hx66 : x₀ ≤ x := hx
  have hx0 : 0 ≤ x := by linarith
  have hx0p : 0 < x₀ := by linarith
  set s := Real.sqrt (x / Δ) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x / Δ := sq_s hx0 hΔ0
  have hs2' : s ^ 2 * Δ = x := by rw [hs2]; field_simp
  have haG : T9G.aG (Δ : ℝ) = 7 * s := rfl
  have hDa : gWH K Δ * T9G.aG (Δ : ℝ) = 1407 / 200 * K * x ^ 2 := by
    rw [haG]; unfold gWH pH pE
    rw [← hxdef, ← hsdef]
    have : 201 / 200 * (K / 640 * (640 * x * s)) * Δ * (7 * s) = 1407 / 200 * K * x * (s ^ 2 * Δ) := by
      ring
    rw [this, hs2']; ring
  have hΛ : T9G.ΛG (Δ : ℝ) ≤ x / 2 := by
    unfold T9G.ΛG
    rw [haG]
    have hspos : 0 < s := by
      rw [hsdef]; apply Real.sqrt_pos.mpr; exact div_pos (by linarith) hΔr
    have h1 : 1 / (5 * (7 * s)) ≤ Real.sqrt Δ := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : s * Real.sqrt Δ = Real.sqrt x := by
        rw [hsdef, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
      have hx1' : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0]; linarith
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_sqrt hΔr.le] at h2
    exact h2
  have hA : Real.exp (1 / 50) - 1 ≤ 1 / 49 := by
    have := exp_le_inv (y := 1 / 50) (by norm_num); norm_num at this ⊢; linarith
  have hB1 : Real.exp (1 / 100) ≤ 100 / 99 := by
    have := exp_le_inv (y := 1 / 100) (by norm_num); norm_num at this ⊢; linarith
  have hB2 : Real.exp (1 / 100) - 1 ≤ 1 / 99 := by linarith
  have hB0 : 0 ≤ Real.exp (1 / 100) - 1 := by
    have := Real.add_one_le_exp (1 / 100 : ℝ); linarith
  have hL : Real.log (4 * (16 * (Δ : ℝ) ^ 2 + 1)) ≤ 3 * x := by
    have h1 : 4 * (16 * (Δ : ℝ) ^ 2 + 1) ≤ (Δ : ℝ) ^ 3 := by
      have : (65 : ℝ) ≤ Δ := le_trans (by norm_num) hΔbig
      linarith [mul_le_mul_of_nonneg_right this (sq_nonneg (Δ : ℝ)), mul_le_mul this this (by norm_num) (by linarith)]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  set C := 50 * (1407 / 200 * K) with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hW : T9G.WbG (Δ : ℝ) (gWH K Δ) (16 * (Δ : ℝ) ^ 2) ≤
      C * x ^ 2 * (501 / 100 * (1 / 49) + 4 * (100 / 99) * (1 / 99) * (x / 2)) + 100 * (3 * x) + 1 := by
    unfold T9G.WbG
    have e : 50 * gWH K Δ * T9G.aG (Δ : ℝ) = C * x ^ 2 := by rw [mul_assoc, hDa, hC]; ring
    rw [e]
    have hΛ0 : 0 ≤ x / 2 := by linarith
    have hpos : 0 ≤ C * x ^ 2 := by positivity
    have k1 : 501 / 100 * (Real.exp (1 / 50) - 1) ≤ 501 / 100 * (1 / 49) := by linarith
    have k2 : 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) * T9G.ΛG (Δ : ℝ) ≤
        4 * (100 / 99) * (1 / 99) * (x / 2) := by
      have hE0 : 0 ≤ 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) := by positivity
      have hE1 : 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) ≤ 4 * (100 / 99) * (1 / 99) := by
        have := mul_le_mul hB1 hB2 hB0 (by norm_num)
        linarith
      calc 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) * T9G.ΛG (Δ : ℝ)
          ≤ 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) * (x / 2) :=
            mul_le_mul_of_nonneg_left hΛ hE0
        _ ≤ 4 * (100 / 99) * (1 / 99) * (x / 2) := mul_le_mul_of_nonneg_right hE1 hΛ0
    have := mul_le_mul_of_nonneg_left (add_le_add k1 k2) hpos
    linarith
  -- the coverage
  have hp0 : 0 ≤ pH K Δ := by unfold pH; have := (pE_posx hΔ hx hx1).le; positivity
  have hp1 := pH_lex hΔ hx hx1 hp hK0.le hK640
  have hsq := pH_sq_mul (K := K) hx0 hΔ0
  rw [← hxdef] at hsq
  have hθ := θH_gex hΔ hx hx1 hp hK0 hK640 hκ hκm1
  rw [← hxdef] at hθ
  -- the final polynomial inequality
  set C3 : ℝ := K ^ 2 * (κm - 1 / 1000 - 34 / 2 ^ 26) - 16 * C * (4 * (100 / 99) * (1 / 99) / 2) with hC3
  set C2 : ℝ := 16 * C * (501 / 100 * (1 / 49)) with hC2
  have hnum' : C2 + 4800 / x₀ + 16 / x₀ ^ 2 ≤ x₀ * C3 := by
    rw [hC2, hC3, hC]; linarith
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  have hC30 : 0 ≤ C3 := by
    have : 0 ≤ C2 + 4800 / x₀ + 16 / x₀ ^ 2 := by positivity
    have h2 : 0 ≤ x₀ * C3 := by linarith
    by_contra hneg; push Not at hneg
    have : x₀ * C3 < 0 := mul_neg_of_pos_of_neg hx0p hneg
    linarith
  have hx2 : x₀ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx0p.le hx66 2
  have q1 : x₀ * C3 * x ^ 2 ≤ C3 * x ^ 3 := by
    have : x₀ * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right hx66 (by positivity)
    have h := mul_le_mul_of_nonneg_left this hC30
    linarith
  have q2 : (C2 + 4800 / x₀ + 16 / x₀ ^ 2) * x ^ 2 ≤ x₀ * C3 * x ^ 2 :=
    mul_le_mul_of_nonneg_right hnum' (by positivity)
  have q3 : 4800 * x ≤ 4800 / x₀ * x ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hx0p]; linarith [mul_le_mul_of_nonneg_left hx66 hx0]
  have q4 : (16 : ℝ) ≤ 16 / x₀ ^ 2 * x ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hfin : 16 * (C * x ^ 2 * (501 / 100 * (1 / 49) + 4 * (100 / 99) * (1 / 99) * (x / 2)) +
      100 * (3 * x) + 1) ≤ K ^ 2 * x ^ 3 * (κm - 1 / 1000 - 34 / 2 ^ 26) := by
    have e1 : 16 * (C * x ^ 2 * (501 / 100 * (1 / 49) + 4 * (100 / 99) * (1 / 99) * (x / 2)) +
        100 * (3 * x) + 1) = C2 * x ^ 2 + (K ^ 2 * (κm - 1 / 1000 - 34 / 2 ^ 26) - C3) * x ^ 3 +
        4800 * x + 16 := by
      rw [hC2, hC3]; ring
    rw [e1]
    have e2 : K ^ 2 * x ^ 3 * (κm - 1 / 1000 - 34 / 2 ^ 26) =
        (K ^ 2 * (κm - 1 / 1000 - 34 / 2 ^ 26) - C3) * x ^ 3 + C3 * x ^ 3 := by ring
    rw [e2]
    linarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **`ResNumHD` at `pH K`** (dense cells, arc count `nAHD`) at a log floor `x ≥ x₀ ≥ 51` (`Δ ≥ 2^80`, `pE ≤ 2^-26`), `100 ≤ K ≤ 640`. -/
theorem resNumHDx {Δ : ℕ} (hΔ : 2 ^ 80 ≤ Δ) {x₀ : ℝ} (hx : x₀ ≤ Real.log Δ) (hx51 : 51 ≤ x₀)
    (hp : pE Δ ≤ 1 / 2 ^ 26) {K δ γ : ℝ} (hK : 100 ≤ K) (hK640 : K ≤ 640)
    (hγ : 0 ≤ γ) : ResNumHD Δ δ γ (gDH K Δ) (θH K δ γ Δ) (gWH K Δ) (nAHD K Δ) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hΔbig : (2 : ℝ) ^ 80 ≤ Δ := by exact_mod_cast hΔ
  set x := Real.log (Δ : ℝ) with hxdef
  have hx66 : x₀ ≤ x := hx
  have hx0 : 0 ≤ x := by linarith
  have hpE := pE_posx hΔ hx (by linarith)
  have hp0 : 0 < pH K Δ := by unfold pH; positivity
  have hp1 := pH_lex hΔ hx (by linarith) hp (by linarith) hK640
  have hsq := pH_sq_mul (K := K) hx0 hΔ0
  rw [← hxdef] at hsq
  have hL : Real.log (32 * (Δ : ℝ) ^ 2) ≤ 3 * x := by
    have h1 : 32 * (Δ : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 3 := by
      have : (32 : ℝ) ≤ Δ := le_trans (by norm_num) hΔbig
      linarith [mul_le_mul_of_nonneg_right this (sq_nonneg (Δ : ℝ))]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  refine ⟨pH K Δ, 1 / 1000, hp0, hp1.trans (by norm_num), by norm_num, by norm_num,
    le_trans (by norm_num) hΔbig, hγ, ?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · -- `pΔ = K x (sΔ)`, `sΔ ≥ 3·10⁴`
    have hs : (30000 : ℝ) ≤ Real.sqrt (x / Δ) * Δ := by
      have h1 : (Real.sqrt (x / Δ) * Δ) ^ 2 = x * Δ := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hx0 hΔr.le)]; field_simp
      have h2 : (30000 : ℝ) ^ 2 ≤ (Real.sqrt (x / Δ) * Δ) ^ 2 := by
        rw [h1]
        have : (30000 : ℝ) ^ 2 ≤ 2 ^ 80 := by norm_num
        linarith [mul_le_mul (by linarith : (1:ℝ) ≤ x) hΔbig (by positivity) hx0]
      exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp h2
    have e : pH K Δ * Δ = K * x * (Real.sqrt (x / Δ) * Δ) := by
      unfold pH pE; rw [← hxdef]; ring
    rw [e]
    have : 100 * x * 30000 ≤ K * x * (Real.sqrt (x / Δ) * Δ) := by
      have a1 : 100 * x ≤ K * x := mul_le_mul_of_nonneg_right hK hx0
      exact mul_le_mul a1 hs (by norm_num) (by positivity)
    linarith
  · -- `ε² p² Δ = K² x³ / 10⁶`
    have e : (1 / 1000 : ℝ) ^ 2 * pH K Δ ^ 2 * Δ = K ^ 2 * x ^ 3 / 10 ^ 6 := by
      have : (1 / 1000 : ℝ) ^ 2 * pH K Δ ^ 2 * Δ = (pH K Δ ^ 2 * Δ) / 10 ^ 6 := by ring
      rw [this, hsq]
    rw [e]
    have hK2 : (10000 : ℝ) ≤ K ^ 2 := by linarith [mul_le_mul hK hK (by norm_num) (by linarith)]
    have hx2 : (2601 : ℝ) ≤ x ^ 2 := by linarith [mul_le_mul (hx51.trans hx66) (hx51.trans hx66) (by norm_num) hx0]
    have h3 : 10000 * 2601 * x ≤ K ^ 2 * x ^ 3 := by
      have : (10000 : ℝ) * 2601 ≤ K ^ 2 * x ^ 2 := mul_le_mul hK2 hx2 (by norm_num) (by positivity)
      have := mul_le_mul_of_nonneg_right this hx0
      linarith
    rw [le_div_iff₀ (by norm_num)]
    linarith

set_option maxHeartbeats 4000000 in
/-- **`NumE` for the packing reserve from the absorber budgets in `Δ` units** (`numE_of_frac` with the packing reserve's
reserve degree `gDH ≤ gΔ`, window bound `gWH` and coverage `θH`). -/
theorem numE_of_fracHx {Δ : ℕ} (hΔ : 2 ^ 80 ≤ Δ) {x₀ : ℝ} (hx : x₀ ≤ Real.log Δ) (hx1 : 1 ≤ x₀)
    (hp : pE Δ ≤ 1 / 2 ^ 26) {K κm δ τ γ s g ρV ρC ρT k rV rC rT : ℝ}
    (hK0 : 0 < K) (hK640 : K ≤ 640) (hκm0 : 0 ≤ κm) (hκm1 : κm ≤ 1)
    (hKn : 16 * 50 * (1407 / 200 * K) * (501 / 100 * (1 / 49)) + 4800 / x₀ + 16 / x₀ ^ 2 ≤
      x₀ * (K ^ 2 * (κm - 1 / 1000 - 34 / 2 ^ 26) -
        16 * 50 * (1407 / 200 * K) * (4 * (100 / 99) * (1 / 99) / 2)))
    (hg : gDH K Δ ≤ g * Δ) (hrV0 : 0 ≤ rV) (hrV : rV ≤ ρV * Δ) (hrC0 : 0 ≤ rC) (hrC : rC ≤ ρC * Δ)
    (hrT : rT ≤ ρT * (Δ : ℝ) ^ 2)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hK : κm ≤ 1 - 2 * δ - γ) (hk : 0 < k)
    (hexp : (k * (s / 2) + (3 * g + ρT) ≤ τ ∧ k + 1 / 4 ≤ (1 - δ) - (g + ρV) / 2) ∨
      k + s / 4 ≤ (1 - δ) - (g + ρV) / 2)
    (hs : 0 ≤ s)
    (hD1 : δ + (g + ρV) / 2 ≤ 4 / 25)
    (h3 : 3 * (γ + g + ρC) < k)
    (hmv : 2 * (γ + g + ρC) ≤ (1 - 2 * (δ + (g + ρV) / 2)) * (k - 3 * (γ + g + ρC)))
    (hup : k - (γ + g + ρC) ≤ 2 * (1 - 2 * (δ + (g + ρV) / 2)) * (k - 3 * (γ + g + ρC))) :
    NumE Δ δ τ γ s (gDH K Δ) (gWH K Δ) (θH K δ γ Δ) rV rC rT (k * Δ) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hpE := pE_posx hΔ hx hx1
  have hp0 : 0 < pH K Δ := by unfold pH; positivity
  have hgD0 : 0 ≤ gDH K Δ := by unfold gDH; positivity
  have hcov := hcov_Hx hΔ hx hx1 hp hK0 hK640 hK hκm0 hκm1 hKn
  set gd := gDH K Δ with hgd
  set Dr : ℝ := (Δ : ℝ) with hDr
  set R : ℝ := γ + g + ρC with hR
  set D1 : ℝ := δ + (g + ρV) / 2 with hD1def
  set r : ℝ := γ * Dr + gd + rC with hr
  set δ1 : ℝ := δ + (gd + rV) / 2 / Dr with hδ1
  have hr_le : r ≤ R * Dr := by rw [hr, hR]; linarith
  have hδ1_le : δ1 ≤ D1 := by
    rw [hδ1, hD1def]
    have : (gd + rV) / 2 / Dr ≤ (g + ρV) / 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hδ1_0 : 0 ≤ δ1 := by rw [hδ1]; positivity
  have ht : 0 < 1 - 2 * D1 := by linarith
  have hΔ80 : 2 ^ 80 ≤ Δ := hΔ
  have hθ0 : 0 < θH K δ γ Δ := by
    refine lt_of_lt_of_le ?_ (θH_gex hΔ hx hx1 hp hK0 hK640 hK hκm1)
    have hx0 : 0 < Real.log Δ := by linarith
    have hx0p : 0 < x₀ := by linarith
    have hpos : 0 < 16 * 50 * (1407 / 200 * K) * (501 / 100 * (1 / 49)) + 4800 / x₀ + 16 / x₀ ^ 2 := by
      positivity
    have hneg : 0 ≤ 16 * 50 * (1407 / 200 * K) * (4 * (100 / 99) * (1 / 99) / 2) := by positivity
    have hY : 0 < K ^ 2 * (κm - 1 / 1000 - 34 / 2 ^ 26) -
        16 * 50 * (1407 / 200 * K) * (4 * (100 / 99) * (1 / 99) / 2) := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hx0p.le hc
      linarith
    have : 0 < K ^ 2 * (κm - 1 / 1000 - 34 / 2 ^ 26) := by linarith
    have h3 : 0 < Real.log Δ ^ 3 := by positivity
    have := mul_pos this h3
    linarith
  refine ⟨hΔ80, hgD0, by unfold gWH; positivity, hrV0, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, hθ0, hcov⟩
  · rcases hexp with ⟨h1, h2⟩ | h1
    · left
      refine ⟨?_, ?_⟩
      · have e1 : k * Dr * (s * Dr / 2) = k * (s / 2) * Dr ^ 2 := by ring
        have e2 : 3 * Dr * gd ≤ 3 * Dr * (g * Dr) := mul_le_mul_of_nonneg_left hg (by positivity)
        have e3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Dr)
        have e4 : 3 * Dr * (g * Dr) = 3 * g * Dr ^ 2 := by ring
        linarith
      · have e := mul_le_mul_of_nonneg_right h2 hΔr.le
        linarith
    · right
      have e := mul_le_mul_of_nonneg_right h1 hΔr.le
      linarith
  · exact hδ1_0
  · linarith
  · have e := mul_lt_mul_of_pos_right h3 hΔr
    have e2 : 3 * R * Dr = 3 * (R * Dr) := by ring
    linarith
  · have hkR : 0 ≤ k - 3 * R := by
      have : 0 ≤ R := by
        have : 0 ≤ g * Dr := le_trans hgD0 hg
        have hg0 : 0 ≤ g := by
          by_contra h; push Not at h; linarith [mul_neg_of_neg_of_pos h hΔr]
        have : 0 ≤ ρC * Dr := le_trans hrC0 hrC
        have hρC : 0 ≤ ρC := by
          by_contra h; push Not at h; linarith [mul_neg_of_neg_of_pos h hΔr]
        rw [hR]; linarith
      linarith
    have e' := mul_le_mul_of_nonneg_right hkR hΔr.le
    have hk3 : 0 ≤ k * Dr - 3 * r := by
      have e2 : (k - 3 * R) * Dr = k * Dr - 3 * (R * Dr) := by ring
      linarith
    have hA'A : k * Dr - 3 * (R * Dr) ≤ k * Dr - 3 * r := by linarith
    have p1 := mul_le_mul_of_nonneg_left hA'A ht.le
    have ht1 : 1 - 2 * D1 ≤ 1 - 2 * δ1 := by linarith
    have p2 := mul_le_mul_of_nonneg_right ht1 hk3
    have a1 : (1 - 2 * D1) * (k * Dr - 3 * (R * Dr)) ≤ (1 - 2 * δ1) * (k * Dr - 3 * r) := by
      linarith
    have a2 : 2 * (R * Dr) ≤ (1 - 2 * D1) * (k * Dr - 3 * (R * Dr)) := by
      have := mul_le_mul_of_nonneg_right hmv hΔr.le
      have e : (1 - 2 * D1) * (k * Dr - 3 * (R * Dr)) = (1 - 2 * D1) * (k - 3 * R) * Dr := by ring
      linarith
    linarith
  · have hkR : 3 * R ≤ k := by linarith
    have hup' : R * (6 * (1 - 2 * D1) - 1) ≤ k * (2 * (1 - 2 * D1) - 1) := by linarith
    have ht1 : 1 - 2 * D1 ≤ 1 - 2 * δ1 := by linarith
    have h16 : 1 / 6 < 1 - 2 * D1 := by linarith
    have b1 : r * (6 * (1 - 2 * δ1) - 1) ≤ R * Dr * (6 * (1 - 2 * δ1) - 1) :=
      mul_le_mul_of_nonneg_right hr_le (by linarith)
    have b2 : 0 ≤ (2 * k - 6 * R) * Dr * ((1 - 2 * δ1) - (1 - 2 * D1)) :=
      mul_nonneg (mul_nonneg (by linarith) hΔr.le) (by linarith)
    have b3 := mul_le_mul_of_nonneg_right hup' hΔr.le
    have goal : r * (6 * (1 - 2 * δ1) - 1) ≤ k * Dr * (2 * (1 - 2 * δ1) - 1) := by
      linarith [b1, b2, b3]
    linarith [goal]

/-- the facts at `Δ ≥ 2^N` from the floor conditions on `N` -/
lemma floor_facts {N : ℕ} (hN80 : 80 ≤ N) {x₀ : ℝ} (hxN : x₀ ≤ (N : ℝ) * 0.6931471803)
    (hpN : 409600 * ((N : ℝ) * 0.6931471808) ^ 3 / 2 ^ N ≤ (1 / 2 ^ 26) ^ 2) {Δ : ℕ} (hΔ : 2 ^ N ≤ Δ) :
    2 ^ 80 ≤ Δ ∧ x₀ ≤ Real.log Δ ∧ pE Δ ≤ 1 / 2 ^ 26 :=
  ⟨le_trans (Nat.pow_le_pow_right (by norm_num) hN80) hΔ, hxN.trans (log_ge hΔ),
    pE_le_of_sq (by omega) hΔ (by positivity) hpN⟩

/-- **The dense branch palette** (`PalED`, cells `|V| ≤ 2Δ + 2`) from the arc-counted absorber with
the packing reserve of arc count `nAHD` (coefficient `4.0233`), at a log floor. -/
theorem palED_of_absEBnHDx {N : ℕ} (hN80 : 80 ≤ N) {x₀ : ℝ} (hxN : x₀ ≤ (N : ℝ) * 0.6931471803)
    (hx51 : 51 ≤ x₀) (hpN : 409600 * ((N : ℝ) * 0.6931471808) ^ 3 / 2 ^ N ≤ (1 / 2 ^ 26) ^ 2)
    {K κm δ τ γ s g ρV ρC ρT k : ℝ} {rV rC rT : ℕ → ℝ}
    (hK : 100 ≤ K) (hK640 : K ≤ 640) (hκm0 : 0 ≤ κm) (hκm1 : κm ≤ 1)
    (hKn : 16 * 50 * (1407 / 200 * K) * (501 / 100 * (1 / 49)) + 4800 / x₀ + 16 / x₀ ^ 2 ≤
      x₀ * (K ^ 2 * (κm - 1 / 1000 - 34 / 2 ^ 26) -
        16 * 50 * (1407 / 200 * K) * (4 * (100 / 99) * (1 / 99) / 2)))
    (hA : Cut.AbsEBn N δ τ γ s (gDH K) (nAHD K) rV rC rT)
    (hg : ∀ Δ : ℕ, 2 ^ N ≤ Δ → gDH K Δ ≤ g * Δ)
    (hb : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ rV Δ ∧ rV Δ ≤ ρV * Δ ∧ 0 ≤ rC Δ ∧ rC Δ ≤ ρC * Δ ∧
      rT Δ ≤ ρT * (Δ : ℝ) ^ 2)
    (hrT : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ rT Δ)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hκ : κm ≤ 1 - 2 * δ - γ) (hk : 0 < k) (hs : 0 ≤ s)
    (hexp : (k * (s / 2) + (3 * g + ρT) ≤ τ ∧ k + 1 / 4 ≤ (1 - δ) - (g + ρV) / 2) ∨
      k + s / 4 ≤ (1 - δ) - (g + ρV) / 2)
    (hD1 : δ + (g + ρV) / 2 ≤ 4 / 25)
    (h3 : 3 * (γ + g + ρC) < k)
    (hmv : 2 * (γ + g + ρC) ≤ (1 - 2 * (δ + (g + ρV) / 2)) * (k - 3 * (γ + g + ρC)))
    (hup : k - (γ + g + ρC) ≤ 2 * (1 - 2 * (δ + (g + ρV) / 2)) * (k - 3 * (γ + g + ρC))) :
    Cut.PalED N δ τ γ s := by
  have hF := fun Δ (h : 2 ^ N ≤ Δ) => floor_facts hN80 hxN hpN h
  refine main_EnWD N δ τ γ s (gDH K) (gDH K) (θH K δ γ) (gWH K) (nAHD K) rV rC rT hA
    (resEnWD_of N δ τ γ s (gDH K) (θH K δ γ) (gWH K) (nAHD K) T11Supp.t11_supp
      (fun Δ hΔ => resNumHDx (hF Δ hΔ).1 (hF Δ hΔ).2.1 hx51 (hF Δ hΔ).2.2 hK hK640 hγ))
    T11Supp.t11_supp hδ (fun Δ hΔ => (hb Δ hΔ).2.2.1) hrT (fun Δ hΔ => ⟨k * Δ, ?_⟩)
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb Δ hΔ
  exact numE_of_fracHx (hF Δ hΔ).1 (hF Δ hΔ).2.1 (by linarith) (hF Δ hΔ).2.2 (by linarith) hK640
    hκm0 hκm1 hKn (hg Δ hΔ) b1 b2 b3 b4 b5 hδ hγ hκ hk hexp hs hD1 h3 hmv hup

end NumEHD
end Pal
end OverfullExplicit.Palette.Bridges
