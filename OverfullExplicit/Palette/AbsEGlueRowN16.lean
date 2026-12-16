import OverfullExplicit.Palette.AbsEGlueRow
import OverfullExplicit.Palette.NumEHN
import OverfullExplicit.Palette.T4FSet16

/-!
# Glue rows with the nibble T12 and Hall8 (`palE_of_rowHN16`): `palE_of_rowHN` with μ = 16 and
the flow absorber's `fExpA16` (`P ≤ 884 nA + 496 H(1+g)`)
-/

namespace OverfullExplicit.Palette.AbsGlue

open OverfullExplicit.Palette.Bridges.Pal (pE pH gDH nAH pE_pos)

noncomputable section

open OverfullExplicit.Palette.Bridges.Pal (palE_of_absEBnHN NibCov θHe gWH) in
set_option maxHeartbeats 1000000 in
/-- **A branch palette from one μ = 16 glue row (Hall8), the packing reserve and the nibble T12**: the box numerics `BoxC`
(at the exact cell data `δ τ γ s`, reserve fraction `g`, `eX = 10g`), the flow absorber's `fExpA` at
`(a, g, h₀)` with `eB ≤ Bm`, work `≤ tm`, the reserve bounds from `pE Δ ≤ b`, and the E2/T12
numerics of `palE_of_absEBnH` with `ρV = cv`, `ρC = cc`, `ρT = tm`. -/
theorem palE_of_rowHN16 {N L n : ℕ} (hN : 96 ≤ N)
    {K κm δ τ γ s g a h0 b Bm tm cv cc hs ℓ ms k : ℝ}
    (hBox : BoxC 16 L n δ τ γ s g (10 * g) Bm tm cv cc hs ℓ ms)
    (hK : 21 ≤ K) (hK640 : K ≤ 640) (hκm0 : 0 ≤ κm) (hκm1 : κm ≤ 1)
    (hnib : ∀ Δ : ℕ, 2 ^ N ≤ Δ →
      NibCov Δ (θHe K (1 / 100) δ γ Δ) (T9G.WbG (Δ : ℝ) (gWH K Δ) (16 * (Δ : ℝ) ^ 2)))
    (hp : ∀ Δ : ℕ, 2 ^ N ≤ Δ → pE Δ ≤ b) (hbg : 4 * (K / 640 * b) ≤ g)
    (hba : 4 / 3 * (9 / 2 + 1 / 100) * (K / 640 * b) ≤ a) (hh0 : 0 < h0)
    (hBm : T4FSet.eBF (3 / 2 * a) g h0 (1 / 2 ^ N) ≤ Bm)
    (ht : tG L g (T4FSet.eRF (3 / 2 * a) g h0 (1 / 2 ^ N)) (T4FSet16.ePF16 (3 / 2 * a) g h0 (1 / 2 ^ N))
      ≤ tm)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hκ : κm ≤ 1 - 2 * δ - γ) (hk : 0 < k)
    (hexp : (k * (s / 2) + (3 * g + tm) ≤ τ ∧ k + 1 / 4 ≤ (1 - δ) - (g + cv) / 2) ∨
      k + s / 4 ≤ (1 - δ) - (g + cv) / 2)
    (hD1 : δ + (g + cv) / 2 ≤ 4 / 25)
    (h3 : 3 * (γ + g + cc) < k)
    (hmv : 2 * (γ + g + cc) ≤ (1 - 2 * (δ + (g + cv) / 2)) * (k - 3 * (γ + g + cc)))
    (hup : k - (γ + g + cc) ≤ 2 * (1 - 2 * (δ + (g + cv) / 2)) * (k - 3 * (γ + g + cc))) :
    Cut.PalE N δ τ γ s := by
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have h96 : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 2 ^ 96 ≤ Δ := fun Δ h => h96_ofK hN h
  have hb0 : 0 ≤ b := by
    have := hp (2 ^ N) le_rfl
    have := (pE_pos (h96 (2 ^ N) le_rfl)).le
    linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) hba
  have hg0 : 0 ≤ g := le_trans (by positivity) hbg
  have hgD : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ gDH K Δ ∧ gDH K Δ ≤ g * Δ := fun Δ h =>
    ⟨gDH_nonnegK hK0 hN h, gDH_leK hK0 hN hbg h (hp Δ h)⟩
  have hF := T4FSet16.fExpA16 N (gDH K) g a h0 hh0 ha0 hgD
  have hu0 : (0 : ℝ) ≤ 1 / 2 ^ N := by positivity
  have hR0 : 0 ≤ T4FSet.eRF (3 / 2 * a) g h0 (1 / 2 ^ N) := by unfold T4FSet.eRF; positivity
  have hP0 : 0 ≤ T4FSet16.ePF16 (3 / 2 * a) g h0 (1 / 2 ^ N) := by unfold T4FSet16.ePF16; positivity
  have hB0 : 0 ≤ T4FSet.eBF (3 / 2 * a) g h0 (1 / 2 ^ N) := by
    unfold T4FSet.eBF
    exact le_trans (by positivity) (le_max_left _ _)
  have hX0 : 0 ≤ T4FSet.eXF g := by unfold T4FSet.eXF; positivity
  have hA := absEB_row (by omega) hBox hδ le_rfl le_rfl hγ le_rfl hs le_rfl hg0 le_rfl hX0
    (by unfold T4FSet.eXF; exact le_rfl) hB0 hBm hR0 hP0 ht hgD
    (fun Δ h => nAH_leK hK0 hba (hp Δ h)) hF
  have ht0 : 0 ≤ tm := le_trans (by unfold tG; positivity) ht
  have hcv : 0 ≤ cv := by have := hBox.kV; have := epsG_pos; linarith
  have hcc : 0 ≤ cc := by have := hBox.kC; have := epsG_pos; linarith
  refine palE_of_absEBnHN (K := K) (κm := κm) (k := k) (g := g) (ρV := cv) (ρC := cc) (ρT := tm)
    hN hK hK640 hκm0 hκm1 hnib hA (fun Δ h => (hgD Δ h).2) ?_ ?_ hδ hγ hκ hk hs hexp hD1 h3 hmv hup
  · intro Δ _
    have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    exact ⟨by positivity, le_rfl, by positivity, le_rfl, le_rfl⟩
  · intro Δ _; positivity

end

end OverfullExplicit.Palette.AbsGlue
