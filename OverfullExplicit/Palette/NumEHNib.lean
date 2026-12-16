import OverfullExplicit.Palette.NumEH
import OverfullExplicit.Palette.WinRNib

/-!
# The packing reserve's T12 numerics for the nibble

The drop-in for `NumE.hcov` (`16 WbG(Δ, gWH, 16Δ²) ≤ θH`, consumed by `cover_trans_winR` at
`MainEH`'s T12 call): `NibCov Δ θ WbG(Δ, gWH K Δ, 16Δ²)`, consumed by `cover_trans_winR_nib`.

* `θHe K ε δ γ Δ = (1-2δ-γ)Δp²(1-34p) - εp²Δ`: the coverage with deviation `ε` (`θH` is `ε = 1/1000`).
* `hcov_H_nib`: `NibCov` at `x = ln Δ ≥ 66` (`Δ ≥ 2^96`) with `M = ⌈c_M x³⌉`, from two linear
  conditions on `(K, κm, ε, c_M)`:
  - coverage: `c_M + 1/66³ ≤ K² (κm - ε - 34/2^26)` (so `M ≤ θ`),
  - windows: `2C a/66 + 2C b + 600/66² + 2/66³ ≤ (3/4) c_M` with `C = 351.75 K`,
    `a = 5.01/49`, `b = 2(100/99)/99` (so `2 WbG ≤ (3/4) M`),
  and `435 ≤ c_M ≤ 1000`.
* `nibcov_21`, `nibcov_28`, `nibcov_32`: the instances at `ε = 1/100`:
  `(K, κm, c_M) = (21, .999, 435)`, `(28, .76, 580)`, `(32, .66, 663)`.
-/

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section NumEHNib
open Cut

/-- the coverage `(1-2δ-γ)Δp²(1-34p) - εp²Δ` -/
noncomputable def θHe (K ε δ γ : ℝ) (Δ : ℕ) : ℝ :=
  (1 - 2 * δ - γ) * Δ * pH K Δ ^ 2 * (1 - 34 * pH K Δ) - ε * pH K Δ ^ 2 * Δ

lemma θHe_ge {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) {K κm ε δ γ : ℝ} (hK0 : 0 < K) (hK640 : K ≤ 640)
    (hκ : κm ≤ 1 - 2 * δ - γ) (hκm1 : κm ≤ 1) :
    K ^ 2 * Real.log Δ ^ 3 * (κm - ε - 34 / 2 ^ 26) ≤ θHe K ε δ γ Δ := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hx := log_ge hΔ
  set x := Real.log (Δ : ℝ) with hxdef
  have hx0 : 0 ≤ x := by push_cast at hx; linarith
  have hp0 : 0 ≤ pH K Δ := by unfold pH; have := (pE_pos hΔ).le; positivity
  have hp1 := pH_le hΔ hK0.le hK640
  have hsq := pH_sq_mul (K := K) hx0 hΔ0
  rw [← hxdef] at hsq
  unfold θHe
  have e : (1 - 2 * δ - γ) * Δ * pH K Δ ^ 2 * (1 - 34 * pH K Δ) - ε * pH K Δ ^ 2 * Δ =
      (pH K Δ ^ 2 * Δ) * ((1 - 2 * δ - γ) * (1 - 34 * pH K Δ) - ε) := by ring
  rw [e, hsq]
  have h34 : 0 ≤ 1 - 34 * pH K Δ := by
    have : (34 : ℝ) * (1 / 2 ^ 26) ≤ 1 := by norm_num
    linarith
  have k1 : κm * (1 - 34 * pH K Δ) ≤ (1 - 2 * δ - γ) * (1 - 34 * pH K Δ) :=
    mul_le_mul_of_nonneg_right hκ h34
  have k2 : κm - 34 / 2 ^ 26 ≤ κm * (1 - 34 * pH K Δ) := by
    by_cases hκ0 : 0 ≤ κm
    · have : κm * (34 * pH K Δ) ≤ 34 / 2 ^ 26 := by
        have : κm * (34 * pH K Δ) ≤ 1 * (34 * (1 / 2 ^ 26)) :=
          mul_le_mul hκm1 (by linarith) (by positivity) (by norm_num)
        linarith
      linarith
    · push Not at hκ0
      have : 0 ≤ 34 * pH K Δ := by positivity
      linarith [mul_le_mul_of_nonneg_right hκ0.le this]
  have hK2 : 0 ≤ K ^ 2 * x ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hK2

set_option maxHeartbeats 4000000 in
/-- **T12's condition for the nibble, packing reserve**: `NibCov Δ θHe WbG(Δ, 1.005pΔ, 16Δ²)` at
`Δ ≥ 2^96`, with `M = ⌈c_M x³⌉`. -/
theorem hcov_H_nib {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) {K κm ε δ γ cM : ℝ} (hK0 : 0 < K)
    (hK640 : K ≤ 640) (hκ : κm ≤ 1 - 2 * δ - γ) (hκm1 : κm ≤ 1)
    (hcM0 : 435 ≤ cM) (hcM1 : cM ≤ 1000)
    (hθ : cM + 1 / 66 ^ 3 ≤ K ^ 2 * (κm - ε - 34 / 2 ^ 26))
    (hWn : 2 * (50 * (1407 / 200 * K)) * (501 / 100 * (1 / 49)) / 66
      + 2 * (50 * (1407 / 200 * K)) * (4 * (100 / 99) * (1 / 99) / 2) + 600 / 66 ^ 2
      + 2 / 66 ^ 3 ≤ 3 / 4 * cM) :
    NibCov Δ (θHe K ε δ γ Δ) (T9G.WbG (Δ : ℝ) (gWH K Δ) (16 * (Δ : ℝ) ^ 2)) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hΔbig : (2 : ℝ) ^ 96 ≤ Δ := by exact_mod_cast hΔ
  have hx := log_ge hΔ
  set x := Real.log (Δ : ℝ) with hxdef
  have hx66 : (66 : ℝ) ≤ x := by push_cast at hx; linarith
  have hx0 : 0 ≤ x := by linarith
  -- the window bound (as in `hcov_H`)
  set s := Real.sqrt (x / Δ) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x / Δ := sq_s hx0 hΔ0
  have hs2' : s ^ 2 * Δ = x := by rw [hs2]; field_simp
  have haG : T9G.aG (Δ : ℝ) = 7 * s := rfl
  have hDa : gWH K Δ * T9G.aG (Δ : ℝ) = 1407 / 200 * K * x ^ 2 := by
    rw [haG]; unfold gWH pH pE
    rw [← hxdef, ← hsdef]
    have : 201 / 200 * (K / 640 * (640 * x * s)) * Δ * (7 * s) =
        1407 / 200 * K * x * (s ^ 2 * Δ) := by ring
    rw [this, hs2']; ring
  have hΛ : T9G.ΛG (Δ : ℝ) ≤ x / 2 := by
    unfold T9G.ΛG
    rw [haG]
    have hspos : 0 < s := by
      rw [hsdef]; apply Real.sqrt_pos.mpr; positivity
    have h1 : 1 / (5 * (7 * s)) ≤ Real.sqrt Δ := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : s * Real.sqrt Δ = Real.sqrt x := by
        rw [hsdef, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
      have hx1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx0]; linarith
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
      C * x ^ 2 * (501 / 100 * (1 / 49) + 4 * (100 / 99) * (1 / 99) * (x / 2)) +
        100 * (3 * x) + 1 := by
    unfold T9G.WbG
    have e : 50 * gWH K Δ * T9G.aG (Δ : ℝ) = C * x ^ 2 := by rw [mul_assoc, hDa, hC]; ring
    rw [e]
    have hΛ0 : 0 ≤ x / 2 := by linarith
    have hpos : 0 ≤ C * x ^ 2 := by positivity
    have k1 : 501 / 100 * (Real.exp (1 / 50) - 1) ≤ 501 / 100 * (1 / 49) := by linarith
    have k2 : 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) * T9G.ΛG (Δ : ℝ) ≤
        4 * (100 / 99) * (1 / 99) * (x / 2) := by
      have hE0 : 0 ≤ 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) := by positivity
      have hE1 : 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) ≤
          4 * (100 / 99) * (1 / 99) := by
        have := mul_le_mul hB1 hB2 hB0 (by norm_num)
        linarith
      calc 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) * T9G.ΛG (Δ : ℝ)
          ≤ 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) * (x / 2) :=
            mul_le_mul_of_nonneg_left hΛ hE0
        _ ≤ 4 * (100 / 99) * (1 / 99) * (x / 2) := mul_le_mul_of_nonneg_right hE1 hΛ0
    have := mul_le_mul_of_nonneg_left (add_le_add k1 k2) hpos
    linarith
  -- `M = ⌈c_M x³⌉`
  have hx3 : (287496 : ℝ) ≤ x ^ 3 := by
    have : (66 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx66 3
    norm_num at this; linarith
  set M : ℕ := ⌈cM * x ^ 3⌉₊ with hMdef
  have hMlo : cM * x ^ 3 ≤ M := Nat.le_ceil _
  have hMhi : (M : ℝ) < cM * x ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨hx66, M, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hcM0 (by positivity : (0:ℝ) ≤ x ^ 3)]
  · -- `M ≤ 4Δ`, from `x⁶/720 ≤ e^x = Δ`
    have h1 := Real.pow_div_factorial_le_exp x hx0 6
    rw [hxdef, Real.exp_log hΔr] at h1
    rw [← hxdef] at h1
    norm_num [Nat.factorial] at h1
    have h2 : x ^ 3 * x ^ 3 ≤ 720 * Δ := by
      have : x ^ 6 = x ^ 3 * x ^ 3 := by ring
      rw [← this]; linarith
    have h3 : 287496 * x ^ 3 ≤ 720 * Δ := le_trans (mul_le_mul_of_nonneg_right hx3 (by positivity)) h2
    have h4 : cM * x ^ 3 ≤ 1000 * x ^ 3 := mul_le_mul_of_nonneg_right hcM1 (by positivity)
    have h5 : (1 : ℝ) ≤ Δ := le_trans (by norm_num) hΔbig
    linarith
  · -- `M ≤ θ`
    have h1 := θHe_ge (ε := ε) hΔ hK0 hK640 hκ hκm1
    rw [← hxdef] at h1
    have h2 : (cM + 1 / 66 ^ 3) * x ^ 3 ≤ K ^ 2 * (κm - ε - 34 / 2 ^ 26) * x ^ 3 :=
      mul_le_mul_of_nonneg_right hθ (by positivity)
    have h3 : 1 ≤ 1 / 66 ^ 3 * x ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; norm_num; linarith
    linarith
  · -- `2 Wb ≤ (3/4) M`
    have hx2 : (66 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx66 2
    have q1 : 2 * C * (501 / 100 * (1 / 49)) * x ^ 2 ≤
        2 * C * (501 / 100 * (1 / 49)) / 66 * x ^ 3 := by
      have : 66 * x ^ 2 ≤ x ^ 3 := by
        have : x ^ 3 = x * x ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hx66 (by positivity)
      have h0 : 0 ≤ 2 * C * (501 / 100 * (1 / 49)) / 66 := by positivity
      have := mul_le_mul_of_nonneg_left this h0
      have e : 2 * C * (501 / 100 * (1 / 49)) / 66 * (66 * x ^ 2) =
          2 * C * (501 / 100 * (1 / 49)) * x ^ 2 := by ring
      linarith
    have q2 : 600 * x ≤ 600 / 66 ^ 2 * x ^ 3 := by
      have : 66 ^ 2 * x ≤ x ^ 3 := by
        have : x ^ 3 = x ^ 2 * x := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hx2 hx0
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith
    have q3 : (2 : ℝ) ≤ 2 / 66 ^ 3 * x ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith
    have q4 := mul_le_mul_of_nonneg_right hWn (by positivity : (0 : ℝ) ≤ x ^ 3)
    have e : 2 * (C * x ^ 2 * (501 / 100 * (1 / 49) + 4 * (100 / 99) * (1 / 99) * (x / 2)) +
        100 * (3 * x) + 1) = 2 * C * (501 / 100 * (1 / 49)) * x ^ 2 +
          2 * C * (4 * (100 / 99) * (1 / 99) / 2) * x ^ 3 + 600 * x + 2 := by ring
    have h5 := mul_le_mul_of_nonneg_left hMlo (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [hC] at q1 e hW q4
    linarith

/-- `(K, κm, c_M) = (21, .999, 435)` at `ε = 1/100` (branch b0). -/
theorem nibcov_21 {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) {δ γ : ℝ} (hκ : 999 / 1000 ≤ 1 - 2 * δ - γ) :
    NibCov Δ (θHe 21 (1 / 100) δ γ Δ) (T9G.WbG (Δ : ℝ) (gWH 21 Δ) (16 * (Δ : ℝ) ^ 2)) :=
  hcov_H_nib hΔ (κm := 999 / 1000) (cM := 435) (by norm_num) (by norm_num) hκ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `(K, κm, c_M) = (28, .76, 580)` at `ε = 1/100` (branches b1, b2). -/
theorem nibcov_28 {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) {δ γ : ℝ} (hκ : 76 / 100 ≤ 1 - 2 * δ - γ) :
    NibCov Δ (θHe 28 (1 / 100) δ γ Δ) (T9G.WbG (Δ : ℝ) (gWH 28 Δ) (16 * (Δ : ℝ) ^ 2)) :=
  hcov_H_nib hΔ (κm := 76 / 100) (cM := 580) (by norm_num) (by norm_num) hκ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `(K, κm, c_M) = (32, .66, 663)` at `ε = 1/100` (branch b3). -/
theorem nibcov_32 {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) {δ γ : ℝ} (hκ : 66 / 100 ≤ 1 - 2 * δ - γ) :
    NibCov Δ (θHe 32 (1 / 100) δ γ Δ) (T9G.WbG (Δ : ℝ) (gWH 32 Δ) (16 * (Δ : ℝ) ^ 2)) :=
  hcov_H_nib hΔ (κm := 66 / 100) (cM := 663) (by norm_num) (by norm_num) hκ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end NumEHNib
end Pal
end OverfullExplicit.Palette.Bridges
