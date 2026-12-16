import OverfullExplicit.AssemblyE5
import OverfullExplicit.FinalE
import OverfullExplicit.Palette.AbsEGlueRowN16
import OverfullExplicit.Leaves.RepairA2

/-!
# The overfull theorem at `2^99` (Hall8 gadget, `μ = 16`)

With the flow absorber's export at `μ = 16` (`fExpA16`, `P ≤ 884 nA + 496 H(1+g)`) and the
glue rows at `BoxC 16` (`palE_of_rowHN16`). Cao–Chen at `k = 2.1·10⁶` (`3·10240·k⁴ = 2^98.915`),
palette at `N = 97` (`3·2^97 = 2^98.585`).

| | τ | m | u |
|---|---|---|---|
| b0 | `τ₁ = 1.25·10⁻⁴` | 0 | 0 |
| b1 | `τ₂ = 7.72·10⁻³` | `τ₁/2` | `u₂ = 5.46·10⁻⁴` |
| b2 | `τP = .17` | `τ₁` | `uP = 1.1·10⁻³` |
| b3 | `τ₃ = .17` | `m₃ = 4.0815·10⁻³` | `u₃ = .0355` |

`m₃ ≥ τ₁/2 + τ₂/2 + zs²/2`, `zs = .01783` (`u₃ = .0346` would suffice with a
one-ended rounding count). glue rows (`μ = 16`, `g = 2⁻³²`, `pE(2^97) ≤ 8.866·10⁻¹⁰`):

| b | K | κm | L,n | κ | a | h₀ | eB ≤ | tG ≤ | cv | cc | h* | λ | ms |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 21 | .999 | 11,2 | 3.92e-5 | 1.75e-10 | 3.4e-5 | 6.2e-4 | 6.98e-6 | .07 | 5.5e-6 | 3e-4 | 3e-4 | 3.01 |
| 1 | 28 | .76 | 11,2 | 3.85e-3 | 2.333e-10 | 3.9e-5 | 7.1e-4 | 9.32e-6 | .013 | 8e-6 | .004 | δ | 2.13 |
| 2 | 28 | .76 | 11,2 | .06 | 2.333e-10 | 3.9e-5 | 7.1e-4 | 9.32e-6 | .013 | .001 | .004 | δ | 2.13 |
| 3 | 32 | .66 | 7,1 | .3005 | 2.666e-10 | 4.2e-5 | 7.6e-4 | 6.86e-6 | .0131 | 2e-5 | .045 | δ | 1.18 |

Binding margins: `hm3` `4.6·10⁻⁸`, `r3s` `8.5·10⁻⁷`, ECon `r2`
`1.4·10⁻⁷`, `hzs` `1.2·10⁻⁵`; b0 `hexp` `4.2·10⁻⁷`, `es` `9·10⁻⁷`; b1 q `.14416/.14477` (0.42%);
b3 q `.1182/.1193`, `hexp` `4.5·10⁻⁴`, `fixV` `1.8·10⁻⁴`; repair `x₀ + u₃ = .035501 ≤ .036`,
`γ₃ + x₀ + u₃ = .0710 ≤ .072`. The repair rectangle `(.036, .151, .036)` at `3·2^94` comes from the
generic `repairRect_P3` (`C = 150000`, threshold `48·150000·2^70 ≤ 3·2^94`) by monotonicity.
-/

namespace OverfullExplicit.FinalE99

open OverfullExplicit.AsmWrap OverfullExplicit.AsmWrap.Assembly
open OverfullExplicit.Partition.EPart (θk x0k partitionThmEw5 ECon ECon5)
open OverfullExplicit.Palette.AbsGlue (BoxC epsG palE_of_rowHN16 tG)
open OverfullExplicit.Palette.Bridges.Pal (nibcov_21 nibcov_28 nibcov_32)
open OverfullExplicit.Palette.Bridges.Pal (pE pE_le_of_sq)

/-- Cao–Chen's `k` -/
abbrev kP : ℕ := 2100000

/-- the pruning level `σ` of branch `b` -/
noncomputable def σP : Fin 4 → ℝ := ![0, 23 / 200, 23 / 200, 23 / 200]
/-- the split edges `m` of branch `b` (units `Δ²`) -/
noncomputable def mP : Fin 4 → ℝ := ![0, 125 / 10 ^ 6 / 2, 125 / 10 ^ 6, 40815 / 10 ^ 7]
/-- the pruned vertices `u` of branch `b` (units `Δ`) -/
noncomputable def uP4 : Fin 4 → ℝ := ![0, 546 / 10 ^ 6, 11 / 10 ^ 4, 355 / 10 ^ 4]
/-- the vertex tolerance of branch `b` -/
noncomputable def δP (b : Fin 4) : ℝ := θk kP + σP b + x0k kP + uP4 b
/-- the colour tolerance of branch `b` (at `N = 97`; deficiency coefficient `3θ`) -/
noncomputable def γP (b : Fin 4) : ℝ :=
  cE (3 * θk kP) (23 / 200) (x0k kP) (mP b) (uP4 b) + 14 / 2 ^ 97
/-- the shore cut of branch `b` -/
noncomputable def τP4 : Fin 4 → ℝ := brτ (125 / 10 ^ 6) (772 / 10 ^ 5) (17 / 100) (17 / 100)
/-- the cover bound of branch `b` -/
noncomputable def sP : Fin 4 → ℝ := ![6, 4002 / 1000, 4003 / 1000, 2168 / 1000]

/-- the direct partition's constants with the rounded second cut -/
theorem econ_P : ECon5 (θk kP) (23 / 200) (x0k kP) (125 / 10 ^ 6) (772 / 10 ^ 5) (17 / 100) (17 / 100)
    (546 / 10 ^ 6) (11 / 10 ^ 4) (355 / 10 ^ 4) (40815 / 10 ^ 7) (2 / 25) (1783 / 10 ^ 5) := by
  unfold θk x0k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  all_goals norm_num

/-- the repair rectangle `(.036, .151, .036)`, from the generic repair (`C = 150000`,
`u ≤ 39/1000`) at its threshold `48·150000·2^70 ≤ 3·2^94` -/
theorem repair_P : OverfullExplicit.Leaves.RepairA.RepairRect (9 / 250) (151 / 1000) (9 / 250)
    (3 * 2 ^ 94) := fun Δ hΔ =>
  OverfullExplicit.Leaves.RepairA.repairRect_P3
    (OverfullExplicit.Leaves.Repair.RepairD.main_r4 OverfullExplicit.Leaves.Circuits.C5_site
      OverfullExplicit.Leaves.B1.B1.main)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Δ
    (le_trans (by norm_num) hΔ)

theorem econsts_P (N0 : ℕ) (h1 : 3 * 2 ^ 97 ≤ N0) (h2 : 3 * (3 * 2 ^ 94) ≤ N0) :
    EConsts5 N0 kP (3 * 2 ^ 94) 97 (23 / 200) (125 / 10 ^ 6) (772 / 10 ^ 5) (17 / 100) (17 / 100)
      (546 / 10 ^ 6) (11 / 10 ^ 4) (355 / 10 ^ 4) (40815 / 10 ^ 7) (9 / 250) (151 / 1000) (9 / 250) δP γP := by
  have hP : (0 : ℝ) < 2 ^ 97 := by positivity
  refine ⟨by norm_num, h2, h1, by norm_num, ?_, ?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, ?_⟩
    all_goals
      try simp only [δP, γP, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat]
      norm_num

theorem covok_P (b : Fin 4) : CovOK (δP b) (γP b) (sP b) (brk b) := by
  fin_cases b <;>
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [δP, γP, sP, σP, uP4, mP, cE, θk, x0k, brk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    norm_num

lemma pE_le_97 {Δ : ℕ} (hΔ : 2 ^ 97 ≤ Δ) : pE Δ ≤ 8866 / 10 ^ 13 :=
  pE_le_of_sq (by norm_num) hΔ (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem pal_P0 : OverfullExplicit.Palette.Cut.PalE 97 (δP 0) (τP4 0) (γP 0) (sP 0) := by
  have hk0 : (999 / 1000 : ℝ) ≤ 1 - 2 * δP 0 - γP 0 := by
    simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; norm_num
  refine palE_of_rowHN16 (L := 11) (n := 2) (K := 21) (κm := 999 / 1000) (g := 1 / 2 ^ 32)
    (a := 1750 / 10 ^ 13) (h0 := 34 / 10 ^ 6) (b := 8866 / 10 ^ 13) (Bm := 62 / 10 ^ 5)
    (tm := 698 / 10 ^ 8) (cv := 7 / 100) (cc := 55 / 10 ^ 7) (hs := 3 / 10 ^ 4) (ℓ := 3 / 10 ^ 4)
    (ms := 301 / 100) (k := 392 / 10 ^ 7) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun Δ h => nibcov_21 (le_trans (by norm_num) h) hk0) (fun Δ h => pE_le_97 h)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold OverfullExplicit.Palette.T4FSet.eBF; norm_num)
    (by unfold tG OverfullExplicit.Palette.T4FSet.eRF OverfullExplicit.Palette.T4FSet16.ePF16; norm_num)
    ?_ ?_ ?_ ?_ (by norm_num) (Or.inl ⟨?_, ?_⟩) ?_ ?_ ?_ ?_
  · refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
    norm_num [epsG]
  all_goals
    (try simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;> norm_num

set_option maxHeartbeats 4000000 in
theorem pal_P1 : OverfullExplicit.Palette.Cut.PalE 97 (δP 1) (τP4 1) (γP 1) (sP 1) := by
  have hk0 : (76 / 100 : ℝ) ≤ 1 - 2 * δP 1 - γP 1 := by
    simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; norm_num
  refine palE_of_rowHN16 (L := 11) (n := 2) (K := 28) (κm := 76 / 100) (g := 1 / 2 ^ 32)
    (a := 2333 / 10 ^ 13) (h0 := 39 / 10 ^ 6) (b := 8866 / 10 ^ 13) (Bm := 71 / 10 ^ 5)
    (tm := 932 / 10 ^ 8) (cv := 13 / 1000) (cc := 8 / 10 ^ 6) (hs := 4 / 1000) (ℓ := δP 1)
    (ms := 213 / 100) (k := 385 / 10 ^ 5) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun Δ h => nibcov_28 (le_trans (by norm_num) h) hk0) (fun Δ h => pE_le_97 h)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold OverfullExplicit.Palette.T4FSet.eBF; norm_num)
    (by unfold tG OverfullExplicit.Palette.T4FSet.eRF OverfullExplicit.Palette.T4FSet16.ePF16; norm_num)
    ?_ ?_ ?_ ?_ (by norm_num) (Or.inl ⟨?_, ?_⟩) ?_ ?_ ?_ ?_
  · refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
    norm_num [epsG]
  all_goals
    (try simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;> norm_num

set_option maxHeartbeats 4000000 in
theorem pal_P2 : OverfullExplicit.Palette.Cut.PalE 97 (δP 2) (τP4 2) (γP 2) (sP 2) := by
  have hk0 : (76 / 100 : ℝ) ≤ 1 - 2 * δP 2 - γP 2 := by
    simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; norm_num
  refine palE_of_rowHN16 (L := 11) (n := 2) (K := 28) (κm := 76 / 100) (g := 1 / 2 ^ 32)
    (a := 2333 / 10 ^ 13) (h0 := 39 / 10 ^ 6) (b := 8866 / 10 ^ 13) (Bm := 71 / 10 ^ 5)
    (tm := 932 / 10 ^ 8) (cv := 13 / 1000) (cc := 1 / 1000) (hs := 4 / 1000) (ℓ := δP 2)
    (ms := 213 / 100) (k := 6 / 100) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun Δ h => nibcov_28 (le_trans (by norm_num) h) hk0) (fun Δ h => pE_le_97 h)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold OverfullExplicit.Palette.T4FSet.eBF; norm_num)
    (by unfold tG OverfullExplicit.Palette.T4FSet.eRF OverfullExplicit.Palette.T4FSet16.ePF16; norm_num)
    ?_ ?_ ?_ ?_ (by norm_num) (Or.inl ⟨?_, ?_⟩) ?_ ?_ ?_ ?_
  · refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
    norm_num [epsG]
  all_goals
    (try simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;> norm_num

set_option maxHeartbeats 4000000 in
theorem pal_P3 : OverfullExplicit.Palette.Cut.PalE 97 (δP 3) (τP4 3) (γP 3) (sP 3) := by
  have hk0 : (66 / 100 : ℝ) ≤ 1 - 2 * δP 3 - γP 3 := by
    simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; norm_num
  refine palE_of_rowHN16 (L := 7) (n := 1) (K := 32) (κm := 66 / 100) (g := 1 / 2 ^ 32)
    (a := 2666 / 10 ^ 13) (h0 := 42 / 10 ^ 6) (b := 8866 / 10 ^ 13) (Bm := 76 / 10 ^ 5)
    (tm := 686 / 10 ^ 8) (cv := 131 / 10 ^ 4) (cc := 2 / 10 ^ 5) (hs := 45 / 1000) (ℓ := δP 3)
    (ms := 118 / 100) (k := 3005 / 10 ^ 4) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun Δ h => nibcov_32 (le_trans (by norm_num) h) hk0) (fun Δ h => pE_le_97 h)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold OverfullExplicit.Palette.T4FSet.eBF; norm_num)
    (by unfold tG OverfullExplicit.Palette.T4FSet.eRF OverfullExplicit.Palette.T4FSet16.ePF16; norm_num)
    ?_ ?_ ?_ ?_ (by norm_num) (Or.inr ?_) ?_ ?_ ?_ ?_
  · refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
    norm_num [epsG]
  all_goals
    (try simp only [δP, γP, sP, τP4, brτ, σP, uP4, mP, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;> norm_num

theorem pal_P : ∀ b : Fin 4, OverfullExplicit.Palette.Cut.PalE 97 (δP b) (τP4 b) (γP b) (sP b) := by
  intro b; fin_cases b
  · exact pal_P0
  · exact pal_P1
  · exact pal_P2
  · exact pal_P3

/-- **The root at `N = 97`** (`k = 2.1·10⁶`, `N = 97`): `LargeBAt N0` for `3·2^97 ≤ N0` and
`3·10240·k⁴ ≤ N0`. -/
theorem largeB_P {N0 : ℕ} (hN65 : 65536 ≤ N0) (h1 : 3 * 2 ^ 97 ≤ N0)
    (hCC : 3 * (10240 * kP ^ 4) ≤ N0) : LargeBAt N0 := by
  have h2 : 3 * (3 * 2 ^ 94) ≤ N0 := le_trans (by norm_num) h1
  exact largeB_E5c hN65 OverfullExplicit.Final.hV (defThmK_of_quartic (by norm_num) hCC)
    (partitionThmEw5 econ_P) repair_P
    OverfullExplicit.Final.hB (fun b => OverfullExplicit.FinalE.palTolEs_of_palE (pal_P b))
    (econsts_P N0 h1 h2) covok_P

/-- **The overfull conjecture for `n ≥ 2^99`** (Hall8 with
`μ = 16`; unconditional). Cao–Chen needs `3·10240·(2.1·10⁶)^4 = 2^98.915`, the palette
`3·2^97 = 2^98.585`. -/
theorem overfull_explicit_99 (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ^ 99 ≤ Fintype.card V) (hdeg : (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3)
    (h2 : IsClassTwo G) : ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree :=
  large_case (largeB_P (by norm_num) (by norm_num) (by norm_num)) V G hn hdeg h2

end OverfullExplicit.FinalE99
