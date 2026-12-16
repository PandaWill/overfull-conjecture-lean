import OverfullExplicit.AssemblyE
import OverfullExplicit.Partition.PartE4

/-!
# The direct-partition root with the survivor-charged deficiency

* `goodPart_of_outE4`: an `OutE` branch is a `GoodPart` with `hE = cE(3θ, ρ, x₀, m, u)Δ²`, from
  `OutE.hdefS` (`2∑(Δ - d)` over the parted vertices, each of degree `≥ (1-θ)Δ`, `n < 3Δ`): the
  total deficiency `∑(Δ - d) ≤ 3Δ²/k` of `DefThmK` is no longer used (`F = 3θ = 3/(8k)`).
* `EConsts4` (as `EConsts` with `BrOK (3θ) …`), `stepG23_E4c`, `largeB_E4c`.
-/

namespace OverfullExplicit.AsmWrap.Assembly

open SimpleGraph
open OverfullExplicit.Leaves.B1.B1 (Cov)
open OverfullExplicit.Partition.EPart (OutE PartitionThmE lowSet θk x0k lowSet_card_le)

open Classical in
/-- **An `OutE` branch is a `GoodPart`, survivor-charged** (`F = 3θ`, no total
deficiency bound needed) with `hv = (θ+σ+x₀+u)Δ`, `hu = (x₀+u)Δ`, `hE = cE Δ²`,
together with its repair constants (`RepOKR`) and palette constants (`PalOKE`). -/
theorem goodPart_of_outE4 {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {part : W → Option (Fin 5)} {bip : Fin 5 → Bool} {side : W → Bool}
    {θ σ ρ x0 τ m u uR lR eR δ γ : ℝ} {Δ₁ N : ℕ}
    (hO : OutE H part bip side H.maxDegree θ σ ρ x0 τ m u) (hθ : 0 ≤ θ)
    (hK : BrOK (3 * θ) θ σ ρ x0 m u uR lR eR δ γ (2 ^ N))
    (hΔ0 : 0 < H.maxDegree) (hm : Fintype.card W < 3 * H.maxDegree)
    (hΔ₁ : Δ₁ ≤ H.maxDegree) (hl1 : 1 ≤ lR * (Δ₁ : ℝ)) (hN : 2 ^ N ≤ H.maxDegree) :
    ∃ gp : GoodPart H, RepOKR gp uR lR eR Δ₁ ∧ PalOKE gp N δ τ γ ∧ gp.part = part ∧ gp.bip = bip := by
  have hΔr : (0 : ℝ) < (H.maxDegree : ℝ) := by exact_mod_cast hΔ0
  have hmr : (Fintype.card W : ℝ) < 3 * (H.maxDegree : ℝ) := by exact_mod_cast hm
  have hΔ₁r : (Δ₁ : ℝ) ≤ (H.maxDegree : ℝ) := by exact_mod_cast hΔ₁
  have hNr : (2 : ℝ) ^ N ≤ (H.maxDegree : ℝ) := by exact_mod_cast hN
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  set Ucard : ℝ := (({v | part v = none} : Set W).ncard : ℝ) with hUc
  have hU0 : 0 ≤ Ucard := Nat.cast_nonneg _
  have hU := hO.hU
  have hS0 : 0 ≤ ∑ v, (Δ - H.degree v) := by
    refine Finset.sum_nonneg (fun v _ => ?_)
    have : (H.degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast H.degree_le_maxDegree v
    linarith
  -- the deficiency bound `hE = cE Δ²`
  have hdefE : (∑ v ∈ Finset.univ.filter (fun v => part v ≠ none),
      (Δ - ∑ w, AM H part bip side v w)) + ∑ v, (Δ - H.degree v) ≤
      cE (3 * θ) ρ x0 m u * Δ ^ 2 := by
    have h1 := hO.hdefS
    have hSP : ∑ v ∈ Finset.univ.filter (fun v => part v ≠ none), (Δ - (H.degree v : ℝ)) ≤
        (3 * θ) * Δ ^ 2 := by
      calc ∑ v ∈ Finset.univ.filter (fun v => part v ≠ none), (Δ - (H.degree v : ℝ))
          ≤ ∑ _v ∈ Finset.univ.filter (fun v => part v ≠ none), θ * Δ := by
            apply Finset.sum_le_sum
            intro v hv
            have hpv := (Finset.mem_filter.mp hv).2
            have : ¬ ((H.degree v : ℝ) < (1 - θ) * Δ) := fun h => hpv (hO.low v h)
            push Not at this
            linarith
        _ = ((Finset.univ.filter (fun v => part v ≠ none)).card : ℝ) * (θ * Δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card W : ℝ) * (θ * Δ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_univ _
        _ ≤ (3 * Δ) * (θ * Δ) := mul_le_mul_of_nonneg_right hmr.le (by positivity)
        _ = (3 * θ) * Δ ^ 2 := by ring
    have h2 : (1 - 2 * ρ) * Ucard * Δ ≤ (1 - 2 * ρ) * ((x0 + u) * Δ) * Δ := by
      have : 0 ≤ 1 - 2 * ρ := by linarith [hK.hρ]
      have := mul_le_mul_of_nonneg_left hU this
      exact mul_le_mul_of_nonneg_right this hΔr.le
    have e : cE (3 * θ) ρ x0 m u * Δ ^ 2 = 2 * ((3 * θ) * Δ ^ 2) + (1 - 2 * ρ) * ((x0 + u) * Δ) * Δ +
        (2 * ρ * x0 + 2 * m) * Δ ^ 2 := by unfold cE; ring
    rw [e]
    exact h1.trans (by linarith)
  have hv4 := hK.hv4
  have hv0' : 0 ≤ (θ + σ + x0 + u) * Δ := mul_nonneg hK.hv0 hΔr.le
  let gp : GoodPart H :=
    { part := part, bip := bip, side := side
      hv := (θ + σ + x0 + u) * Δ
      hu := (x0 + u) * Δ
      hE := cE (3 * θ) ρ x0 m u * Δ ^ 2
      hv0 := hv0'
      hU := hU
      hne := hO.hne
      hdeg := by
        intro v hv
        refine le_trans ?_ (hO.hdeg v hv)
        have : Ucard ≤ (x0 + u) * Δ := hU
        nlinarith
      hdef := hdefE
      h6 := by nlinarith
      hΔ0 := hΔ0
      hm3 := hm
      hsmall := by nlinarith }
  refine ⟨gp, ?_, ?_, rfl, rfl⟩
  · have hlR0 : 0 ≤ lR := le_trans hK.hv0 hK.hlR
    refine ⟨hΔ₁, ?_, ?_, ?_, ?_⟩
    · exact hl1.trans (mul_le_mul_of_nonneg_left hΔ₁r hlR0)
    · exact mul_le_mul_of_nonneg_right hK.hlR hΔr.le
    · exact mul_le_mul_of_nonneg_right hK.huR hΔr.le
    · show cE (3 * θ) ρ x0 m u * Δ ^ 2 + (x0 + u) * Δ * Δ ≤ 2 * (eR * Δ ^ 2)
      have := mul_le_mul_of_nonneg_right hK.heR (sq_nonneg Δ)
      nlinarith
  · refine ⟨hO.hcut, mul_le_mul_of_nonneg_right hK.hδ hΔr.le, hN, ?_⟩
    show cE (3 * θ) ρ x0 m u * Δ ^ 2 / Δ + 14 ≤ γ * Δ
    have e : cE (3 * θ) ρ x0 m u * Δ ^ 2 / Δ = cE (3 * θ) ρ x0 m u * Δ := by field_simp
    rw [e]
    have hP0 : (0 : ℝ) < 2 ^ N := by positivity
    have h14 : 14 ≤ 14 / (2 : ℝ) ^ N * Δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hP0]; nlinarith
    have := mul_le_mul_of_nonneg_right hK.hγ hΔr.le
    nlinarith

end OverfullExplicit.AsmWrap.Assembly
