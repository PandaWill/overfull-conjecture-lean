import OverfullExplicit.AssemblyE4
import OverfullExplicit.Partition.PartE5

/-!
# The direct-partition root with the rounded second cut

`EConsts5` (the three-cell split cost `m₃` is a parameter), `stepG23_E5c`,
`largeB_E5c`: as `largeB_E4c`, from `PartitionThmEw5` (`partitionThmEw5`).
-/

namespace OverfullExplicit.AsmWrap.Assembly

open SimpleGraph
open OverfullExplicit.Leaves.B1.B1 (Cov)
open OverfullExplicit.Partition.EPart (OutE PartitionThmE lowSet θk x0k lowSet_card_le)

/-- **The numeric side conditions of the direct-partition root, survivor-charged**: `EConsts` with the
deficiency coefficient `F = 3θ` in every `BrOK` and the three-cell split cost `m₃` a parameter. -/
structure EConsts5 (N0 k Δ₁ N : ℕ) (ρ τ1 τ2 τP τ3 u2 uP u3 m3 uR lR eR : ℝ)
    (δ γ : Fin 4 → ℝ) : Prop where
  k0 : 0 < k
  N0Δ₁ : 3 * Δ₁ ≤ N0
  N0N : 3 * 2 ^ N ≤ N0
  hl1 : 1 ≤ lR * (Δ₁ : ℝ)
  b0 : BrOK (3 * θk k) (θk k) 0 ρ (x0k k) 0 0 uR lR eR (δ 0) (γ 0) (2 ^ N)
  b1 : BrOK (3 * θk k) (θk k) ρ ρ (x0k k) (τ1 / 2) u2 uR lR eR (δ 1) (γ 1) (2 ^ N)
  b2 : BrOK (3 * θk k) (θk k) ρ ρ (x0k k) τ1 uP uR lR eR (δ 2) (γ 2) (2 ^ N)
  b3 : BrOK (3 * θk k) (θk k) ρ ρ (x0k k) m3 u3 uR lR eR (δ 3) (γ 3) (2 ^ N)

/-- **G2 + G3 on the direct-partition root with the cell counts, survivor-charged**: palettes `PalTolEs` with cover bounds `s b`. -/
theorem stepG23_E5c {N0 k Δ₁ N : ℕ} {ρ τ1 τ2 τP τ3 u2 uP u3 m3 uR lR eR : ℝ} {δ γ s : Fin 4 → ℝ}
    (hDef : DefThmK N0 k)
    (hP : OverfullExplicit.Partition.EPart.PartitionThmEw5 (θk k) ρ (x0k k) τ1 τ2 τP τ3 u2 uP u3 m3)
    (hR : OverfullExplicit.Leaves.RepairA.RepairRect uR lR eR Δ₁) (hB : BalanceThm)
    (hPal : ∀ b : Fin 4, PalTolEs N (δ b) (brτ τ1 τ2 τP τ3 b) (γ b) (s b))
    (hK : EConsts5 N0 k Δ₁ N ρ τ1 τ2 τP τ3 u2 uP u3 m3 uR lR eR δ γ)
    (hC : ∀ b : Fin 4, CovOK (δ b) (γ b) (s b) (brk b)) : StepG23At N0 := by
  intro W _ _ H _ hN hm hnoiso hnc hmin hfeas
  obtain ⟨hS, hX⟩ := hDef W H hN hm hnoiso hnc hmin
  have hΔ0 : 0 < H.maxDegree := by omega
  have hΔr : (0 : ℝ) < H.maxDegree := by exact_mod_cast hΔ0
  have hmr : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hK.k0
  have hΔ₁ : Δ₁ ≤ H.maxDegree := by have := hK.N0Δ₁; omega
  have hNΔ : 2 ^ N ≤ H.maxDegree := by have := hK.N0N; omega
  have hθ : 0 ≤ θk k := by unfold θk; positivity
  have hlow := lowSet_card_le hK.k0 hmr hX
  have finish : ∀ (b : Fin 4) {part : W → Option (Fin 5)} {bip : Fin 5 → Bool} {side : W → Bool}
      {σ m u : ℝ}, OutE H part bip side H.maxDegree (θk k) σ ρ (x0k k) (brτ τ1 τ2 τP τ3 b) m u →
      BrOK (3 * θk k) (θk k) σ ρ (x0k k) m u uR lR eR (δ b) (γ b) (2 ^ N) →
      brk b ≤ OverfullExplicit.Partition.EPart.wcount part bip → False := by
    intro b part bip side σ m u hO hb hcnt
    obtain ⟨gp, hr, pk, hpart, hbipe⟩ :=
      goodPart_of_outE4 (N := N) hO hθ (by exact_mod_cast hb) hΔ0 hm hΔ₁ hK.hl1 hNΔ
    obtain ⟨g, hg⟩ := boundary_stepE hR hB H hm hmin hfeas gp hr
    exact hnc (glue_stepEs (hPal b) H gp pk
      (covP_of_count gp pk (brk b) (hC b) (by rw [hpart, hbipe]; exact hcnt)) g hg)
  have hone : ∀ (part : W → Option (Fin 5)) (bip : Fin 5 → Bool), (∃ v, part v ≠ none) →
      1 ≤ OverfullExplicit.Partition.EPart.wcount part bip := by
    intro part bip ⟨v, hv⟩
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hv
    unfold OverfullExplicit.Partition.EPart.wcount
    have hmem : i ∈ Finset.univ.filter (fun i : Fin 5 => ∃ v, part v = some i) := by
      simp; exact ⟨v, hi⟩
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) hmem)
    split_ifs <;> norm_num
  rcases hP W H hΔ0 hmr hlow with ⟨p, bp, _, h⟩ | ⟨_, _, _, h, hc⟩ | ⟨_, _, _, h, hc⟩ | ⟨_, _, _, h, hc⟩
  · exact finish 0 h hK.b0 (hone p bp h.hne)
  · exact finish 1 h hK.b1 hc
  · exact finish 2 h hK.b2 hc
  · exact finish 3 h hK.b3 hc

/-- **Theorem B on the direct-partition root with the cell counts, survivor-charged, rounded second cut**. -/
theorem largeB_E5c {N0 k Δ₁ N : ℕ} {ρ τ1 τ2 τP τ3 u2 uP u3 m3 uR lR eR : ℝ} {δ γ s : Fin 4 → ℝ}
    (hN65 : 65536 ≤ N0) (hV : VizingThm) (hDef : DefThmK N0 k)
    (hP : OverfullExplicit.Partition.EPart.PartitionThmEw5 (θk k) ρ (x0k k) τ1 τ2 τP τ3 u2 uP u3 m3)
    (hR : OverfullExplicit.Leaves.RepairA.RepairRect uR lR eR Δ₁) (hB : BalanceThm)
    (hPal : ∀ b : Fin 4, PalTolEs N (δ b) (brτ τ1 τ2 τP τ3 b) (γ b) (s b))
    (hK : EConsts5 N0 k Δ₁ N ρ τ1 τ2 τP τ3 u2 uP u3 m3 uR lR eR δ γ)
    (hC : ∀ b : Fin 4, CovOK (δ b) (γ b) (s b) (brk b)) : LargeBAt N0 :=
  largeBAt_of_steps hN65 (stepG1At_of_vizing hN65 hV) (stepG23_E5c hDef hP hR hB hPal hK hC)

end OverfullExplicit.AsmWrap.Assembly
