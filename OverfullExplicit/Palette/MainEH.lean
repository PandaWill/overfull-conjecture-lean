import OverfullExplicit.Palette.WinR

/-!
# The palette theorem with the packing reserve and restricted windows

* `Cut.ResEnW`: the reserve Prop. It may use the first transport (E2 on the cell, the
  expansion `κ` and its numerics are hypotheses), and exports the restricted window bound
  `#{b : PD s(b,z), abz allowed} ≤ gW Δ` in place of the sample degree.
* `Pal.main_EnW`: `main_En` with `ResEnW`, G's packing over the restricted windows (`t9wAtGR`) and
  T12 over them (`cover_trans_winR`); `NumE` is used with `gW` in the sample-degree slot.
-/

namespace OverfullExplicit.Palette.Cut

open Finset
open Bridges.Pal (Bal Dec Dg)

open Classical in
/-- **the packing reserve** in `Δ` units: as `ResEnC`, given an expansion `κ` with the first transport's
numerics, with the restricted window bound `gW`. -/
def ResEnW (N : ℕ) (δ τ γ s : ℝ) (gD g0 θ gW nA : ℕ → ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ →
    (bip → ∀ u v, H.Adj u v → side u ≠ side v) →
    ShoreCutΔ H bip side Δ τ → ((CovW bip side).card : ℝ) ≤ s * Δ →
    Bal bip side H.Adj (fun v c => c ∈ P v) →
    (∀ v, (P v).card = H.degree v ∧ (Δ : ℝ) ≤ (P v).card + δ * Δ) →
    (∀ c, (({v | (bip → side v) ∧ c ∉ P v}.ncard : ℕ) : ℝ) ≤ γ * Δ ∧
      (({v | (bip → side v = false) ∧ c ∉ P v}.ncard : ℕ) : ℝ) ≤ γ * Δ) →
    ∀ κ : ℝ, 0 < κ →
    ((κ * (s * Δ / 2) ≤ τ * (Δ : ℝ) ^ 2 ∧ κ + Δ / 4 ≤ (1 - δ) * Δ) ∨ κ + s * Δ / 4 ≤ (1 - δ) * Δ) →
    0 ≤ δ → δ ≤ 4 / 25 → 3 * (γ * Δ) < κ → 2 * (γ * Δ) ≤ (1 - 2 * δ) * (κ - 3 * (γ * Δ)) →
    κ - γ * Δ ≤ 2 * (1 - 2 * δ) * (κ - 3 * (γ * Δ)) →
    ∃ (De : V → V → Prop) (Dc : V → Fin Δ → Prop) (De0 : V → V → Prop) (Dc0 : V → Fin Δ → Prop),
    (∀ u v, De u v → De v u ∧ H.Adj u v) ∧ (∀ v c, Dc v c → c ∈ P v) ∧ Dec De Dc ∧
    Dg De Dc (gD Δ) ∧
    (∀ u v, De0 u v → De0 v u ∧ De u v) ∧ (∀ v c, Dc0 v c → Dc v c) ∧ Dg De0 Dc0 (g0 Δ) ∧
    (∀ u v, H.Adj u v → θ Δ ≤ {c | Dc0 u c ∧ Dc0 v c}.ncard) ∧
    (∀ v c, c ∈ P v → θ Δ ≤ {u | De0 v u ∧ Dc0 u c}.ncard) ∧
    arcs De Dc ≤ nA Δ ∧
    ∀ a z, (((univ.filter fun b => Bridges.Pal.PD De0 Dc0 s(b, z) ∧ T10.Alw H P a b z) :
      Finset (V ⊕ Fin Δ)).card : ℝ) ≤ gW Δ

end OverfullExplicit.Palette.Cut

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section MainEW
open Cut
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

/-- **The numerics of the packing reserve at one `Δ`**: a packing probability `p` and deviation `ε` with
`prelim_H`'s size conditions, giving the reserve degree `gD ≥ 4pΔ`, the window bound
`gW ≥ 1.005pΔ`, the coverage `θ ≤ (1-2δ-γ)Δp²(1-34p) - εp²Δ` and the arc count
`nA ≥ (4/3)(4.5pΔ² + pΔ²/100)`. -/
def ResNumH (Δ : ℕ) (δ γ gD θ gW nA : ℝ) : Prop :=
  ∃ p ε : ℝ, 0 < p ∧ p ≤ 1 / 1000 ∧ 0 < ε ∧ ε ≤ 1 ∧ (64 : ℝ) ≤ Δ ∧ 0 ≤ γ ∧
    10 ^ 6 * Real.log (32 * (Δ : ℝ) ^ 2) ≤ p * Δ ∧
    17 / 2 * Real.log (32 * (Δ : ℝ) ^ 2) ≤ ε ^ 2 * p ^ 2 * Δ ∧
    4 * p * Δ ≤ gD ∧ 201 / 200 * p * Δ ≤ gW ∧
    θ ≤ (1 - 2 * δ - γ) * Δ * p ^ 2 * (1 - 34 * p) - ε * p ^ 2 * Δ ∧
    4 / 3 * (p * (9 / 2 * (Δ : ℝ) ^ 2) + p * (Δ : ℝ) ^ 2 / 100) ≤ nA

set_option maxHeartbeats 4000000 in
/-- **the packing reserve** (`ResEnW`) from E2 on the cell and `prelim_H` (`ResH.resH_Gp`). -/
theorem resEnW_of (N : ℕ) (δ τ γ s : ℝ) (gD θ gW nA : ℕ → ℝ) (hT : H4supp)
    (hnum : ∀ Δ : ℕ, 2 ^ N ≤ Δ → ResNumH Δ δ γ (gD Δ) (θ Δ) (gW Δ) (nA Δ)) :
    ResEnW N δ τ γ s gD gD θ gW nA := by
  intro V _ _ H _ Δ P bip side hN hV3 hbip hcut hW hBal hprop hmiss κ hκ hexp hδ hδ4 h3 hmv hup
  obtain ⟨p, ε, hp, hp1, hε, hε1, hΔ64, hγ, hpD, hε2, hgD, hgW, hθ, hnA⟩ := hnum Δ hN
  have hΔpos : 0 < Δ := by
    have : (0 : ℝ) < Δ := by linarith
    exact_mod_cast this
  have hΔR : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hPd : ∀ v, (P v).card = H.degree v := fun v => (hprop v).1
  have hmin : ∀ v, (1 - δ) * Δ ≤ H.degree v := by
    intro v
    have h1 := (hprop v).2
    have e : ((P v).card : ℝ) = H.degree v := by exact_mod_cast (hprop v).1
    linarith
  -- the first transport: E2 on the cell
  have hExp : ExpCut H bip side κ := by
    rcases hexp with ⟨hb1, hb2⟩ | ha
    · refine expCut_D H H bip side hbip (fun u v h => h) (Δ : ℝ) τ s κ ((1 - δ) * Δ) 0 hκ.le hW hcut
        hmin ?_ (by linarith) hb2
      have : (univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro q _ hq; exact hq.2 hq.1
      rw [this]; simp
    · exact expCut_D2 H bip side hbip (Δ : ℝ) s κ ((1 - δ) * Δ) hκ.le hW hmin ha
  obtain ⟨w, hw1, hw2, hw3⟩ := hT δ κ (γ * Δ) hδ hδ4 hκ h3 hmv hup V H Δ P bip side hbip hExp hBal
    (fun v => (hprop v).2) hmiss
  -- the neighbourhood colour misses
  have hcolT : ∀ c : Fin Δ, ((univ.filter fun v => (bip = true → side v = true) ∧ c ∉ P v).card : ℝ)
      ≤ γ * Δ := by
    intro c; have := (hmiss c).1; rw [T2.ncard_filter] at this; exact this
  have hcolF : ∀ c : Fin Δ, ((univ.filter fun v => (bip = true → side v = false) ∧ c ∉ P v).card : ℝ)
      ≤ γ * Δ := by
    intro c; have := (hmiss c).2; rw [T2.ncard_filter] at this; exact this
  have hcol := T10B.hcol_of_sides H P bip side (γ * Δ) hbip hcolT hcolF
  obtain ⟨𝒬, hTri, hdisj, hDg, hwin, hc1, hc2, harc⟩ := ResH.resH_Gp H P δ γ hδ hγ hΔ64 hV3
    (fun v => by convert hPd v) (fun v => (hprop v).2) hcol w (fun u v c => (hw1 u v c)) hw2 hw3
    p ε hp hp1 hε hε1 hpD hε2
  have hshapeE : ∀ s ∈ 𝒬, ∃ a b c, H.Adj a b ∧ s = {Sum.inl a, Sum.inl b, Sum.inr c} := by
    intro s hs; obtain ⟨a, b, c, h1, -, -, h4⟩ := hTri s hs; exact ⟨a, b, c, h1, h4⟩
  have hshapeC : ∀ s ∈ 𝒬, ∃ a b c, c ∈ P a ∧ c ∈ P b ∧ s = {Sum.inl a, Sum.inl b, Sum.inr c} := by
    intro s hs; obtain ⟨a, b, c, -, h2, h3, h4⟩ := hTri s hs; exact ⟨a, b, c, h2, h3, h4⟩
  have hDgg : Dg (TE 𝒬) (TC 𝒬) (gD Δ) :=
    ⟨fun v => (hDg.1 v).trans hgD, fun c => (hDg.2 c).trans hgD⟩
  refine ⟨TE 𝒬, TC 𝒬, TE 𝒬, TC 𝒬, fun u v h => ⟨te_symm h, te_shape (R := H.Adj)
    (fun a b hab => hab.symm) hshapeE h⟩, fun v c h => tc_shape (C := fun v c => c ∈ P v) hshapeC h,
    dec_of_tri H P hΔpos hTri hdisj, hDgg, fun u v h => ⟨te_symm h, h⟩, fun v c h => h, hDgg,
    fun u v huv => (hθ.trans (hc1 u v huv)), fun v c hc => (hθ.trans (hc2 v c hc)), ?_,
    fun a z => (hwin a z).trans hgW⟩
  have hV : 3 / 2 * (Fintype.card V : ℝ) * Δ ≤ 9 / 2 * (Δ : ℝ) ^ 2 := by nlinarith
  have : p * (3 / 2 * Fintype.card V * Δ) ≤ p * (9 / 2 * (Δ : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hV hp.le
  linarith

end MainEW
end Pal
end OverfullExplicit.Palette.Bridges
