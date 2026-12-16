import OverfullExplicit.Palette.AbsEGlue
import OverfullExplicit.Palette.NumEH

/-!
# Glue rows for arbitrary box numerics, and the packing reserve at any `K`

* `absEB_row`: a `BoxC` row (checked by `norm_num` at the call site) and the flow absorber's export give the
  direct-partition absorber `Cut.AbsEBn` with outputs `cv Δ`, `cc Δ`, `tm Δ²`.  This is the body of
  `absEB_b0 … absEB_d2` with every constant a parameter (`cc`,
  `h*`, `λ`, `ms`).
* `gDH_leK`, `gDH_nonnegK`, `nAH_leK`: the reserve degree / arc count of `pH K` from a `pE` bound,
  any `K > 0` (generalises `FinalEH`'s `K = 128`, `180` lemmas).
-/

namespace OverfullExplicit.Palette.AbsGlue

open OverfullExplicit.Palette.Bridges.Pal (pE pH gDH nAH pE_pos)

noncomputable section

set_option maxHeartbeats 1000000 in
/-- **A glue row**: the box numerics `BoxC` at the extremes `δm τm γm sm gm Xm Bm tm` and the flow absorber's
export give `Cut.AbsEBn` with vertex cap `cv Δ`, colour cap `cc Δ` and size `tm Δ²`. -/
theorem absEB_row {N μ L n : ℕ} (hN : 80 ≤ N)
    {δ τ γ s g eX eB eR eP a δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms : ℝ} {gD nA : ℕ → ℝ}
    (hBox : BoxC μ L n δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ δm) (hτ : τm ≤ τ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ γm) (hs0 : 0 ≤ s)
    (hs : s ≤ sm) (hg0 : 0 ≤ g) (hg : g ≤ gm) (hX0 : 0 ≤ eX) (hX : eX ≤ Xm) (hB0 : 0 ≤ eB)
    (hB : eB ≤ Bm) (hR0 : 0 ≤ eR) (hP0 : 0 ≤ eP) (ht : tG L g eR eP ≤ tm)
    (hgD : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ gD Δ ∧ gD Δ ≤ g * Δ)
    (hnA : ∀ Δ : ℕ, 2 ^ N ≤ Δ → nA Δ ≤ a * (Δ : ℝ) ^ 2) (hF : T4FSet.FExpA N gD a μ eB eX eR eP) :
    Cut.AbsEBn N δ τ γ s gD nA (fun Δ => cv * Δ) (fun Δ => cc * Δ)
      (fun Δ => tm * (Δ : ℝ) ^ 2) := by
  have hC := glueC_of_box hBox hδ0 hδ hτ hγ0 hγ hs0 hs hg0 hg hX0 hX hB0 hB hR0 hP0 ht
  exact absEBn_mono (absEBn_of_glue hN hC hgD hnA hF) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun Δ => mul_le_mul_of_nonneg_right ht (sq_nonneg _))

lemma h96_ofK {N : ℕ} (hN : 96 ≤ N) {Δ : ℕ} (hΔ : 2 ^ N ≤ Δ) : 2 ^ 96 ≤ Δ :=
  le_trans (Nat.pow_le_pow_right (by norm_num) hN) hΔ

/-- the reserve degree `gDH K` is nonnegative (`K ≥ 0`) -/
lemma gDH_nonnegK {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN : 96 ≤ N) {Δ : ℕ} (hΔ : 2 ^ N ≤ Δ) :
    0 ≤ gDH K Δ := by
  have := (pE_pos (h96_ofK hN hΔ)).le
  unfold gDH pH; positivity

/-- `gDH K Δ ≤ gΔ` from `pE Δ ≤ b` and `4(K/640)b ≤ g` -/
lemma gDH_leK {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN : 96 ≤ N) {b g : ℝ} (hbg : 4 * (K / 640 * b) ≤ g)
    {Δ : ℕ} (hΔ : 2 ^ N ≤ Δ) (hp : pE Δ ≤ b) : gDH K Δ ≤ g * Δ := by
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  unfold gDH pH
  have hK6 : 0 ≤ K / 640 := by positivity
  have : 4 * (K / 640 * pE Δ) ≤ g := le_trans (by nlinarith) hbg
  have := mul_le_mul_of_nonneg_right this hΔ0
  linarith

/-- `nAH K Δ ≤ aΔ²` from `pE Δ ≤ b` and `(4/3)(4.51)(K/640)b ≤ a` -/
lemma nAH_leK {K : ℝ} (hK : 0 ≤ K) {b a : ℝ} (hba : 4 / 3 * (9 / 2 + 1 / 100) * (K / 640 * b) ≤ a)
    {Δ : ℕ} (hp : pE Δ ≤ b) : nAH K Δ ≤ a * (Δ : ℝ) ^ 2 := by
  have hΔ2 : (0 : ℝ) ≤ (Δ : ℝ) ^ 2 := sq_nonneg _
  unfold nAH pH
  have e : 4 / 3 * (K / 640 * pE Δ * (9 / 2 * (Δ : ℝ) ^ 2) + K / 640 * pE Δ * (Δ : ℝ) ^ 2 / 100) =
      (4 / 3 * (9 / 2 + 1 / 100) * (K / 640 * pE Δ)) * (Δ : ℝ) ^ 2 := by ring
  rw [e]
  have hK6 : 0 ≤ K / 640 := by positivity
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hba) hΔ2
  nlinarith

end

end OverfullExplicit.Palette.AbsGlue
