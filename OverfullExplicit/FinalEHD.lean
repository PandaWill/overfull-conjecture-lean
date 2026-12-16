import OverfullExplicit.AssemblyED
import OverfullExplicit.FinalE
import OverfullExplicit.Palette.AbsEGlue
import OverfullExplicit.Palette.NumEHD
import OverfullExplicit.Palette.T4FSet16
import OverfullExplicit.Leaves.RepairA2

/-!
# The dense headline: 1-factorization at `2^94`

* **Dense partition at `k = 2^19`, `ρ = .09`** (`econ_dense19`, `partitionThmE_dense19`):
  `τ₁ = .002`, `u₂ = .012`, `uP = .026` (three-cell fields `τ₂ = .0025`, `u₃ = .06` unused),
  automatic `τA = τP = .18`, `w = 4.01 - 2δ₂`.  Branch tolerances `δD9`, `γD9`, cuts `τD9`, covers
  `sD9 = (4.01, 2.05, 2.08)`.
* **glue rows** (`absEB_dd0/1/2`, `BoxC` with `μ = 16` (Hall8; the rows also pass at `μ = 24`, since `BoxC` is monotone in `μ` and `ePF16 ≤ ePF`), `L = 7`, `n = 1`, `g ≤ 2^-27`):
  `(cv, cc, h*, ms) = (.093, 1.4e-4, .001, 2.01)`, `(.086, .01, .021, 1.10)`, `(.086, .005, .0365, 1.12)`;
  `eB ≤ .0029 / .00339 / .00339`, work `tG ≤ 1.32e-4 / 1.8e-4 / 1.8e-4`.
* **the packing reserve per branch**: `K = 126` (`κm = .99`) on d0, `K = 172` (`κm = .73`) on d1/d2;
  arc bound `a = 3.95e-9 / 5.4e-9`.
* `one_factorization_94`: `A = Δ₁ = 48·150000·2^70`, the dense palette `PalED` at `N = 92`
  (`x₀ = 63`, cells `|V| ≤ 2Δ + 2`, coefficient `4.0233`), repair `repairRect_E_P3`.
-/

namespace OverfullExplicit.Palette.AbsGlue.DN

open OverfullExplicit.AsmWrap OverfullExplicit.AsmWrap.Assembly
open OverfullExplicit.Partition.EPart (θk x0k ECon PartitionThmEDense partitionThmEDense)
open OverfullExplicit.Palette.Bridges.Pal (pE pE_le_of_sq pH gDH nAH nAHD pE_posx palED_of_absEBnHDx)

noncomputable section

/-! ### The dense partition at `k = 2^19`, `ρ = 9/100` -/

theorem econ_dense19 :
    ECon (θk (2 ^ 19)) (9 / 100) (x0k (2 ^ 19)) (1 / 500) (1 / 400) (9 / 50) (9 / 50)
      (12 / 1000) (26 / 1000) (6 / 100) := by
  unfold θk x0k
  constructor <;> norm_num

/-- the dense automatic-cut slack `w = 4.01 - 2δ₂` -/
noncomputable def wD19 : ℝ := 401 / 100 - 2 * (1 - θk (2 ^ 19) - 9 / 100 - x0k (2 ^ 19) - 12 / 1000)

theorem partitionThmE_dense19 :
    PartitionThmEDense (θk (2 ^ 19)) (9 / 100) (x0k (2 ^ 19)) (1 / 500) (9 / 50) (9 / 50)
      (12 / 1000) (26 / 1000) wD19 :=
  partitionThmEDense econ_dense19 (by unfold wD19 θk x0k; norm_num) (by unfold θk x0k; norm_num)
    (by unfold wD19 θk x0k; norm_num)

/-- the dense pruning level of branch `b` -/
noncomputable def σD9 : Fin 3 → ℝ := ![0, 9 / 100, 9 / 100]
/-- the dense split edges of branch `b` (`τ₁/2`, `τ₁`) -/
noncomputable def mD9 : Fin 3 → ℝ := ![0, 1 / 500 / 2, 1 / 500]
/-- the dense pruned vertices of branch `b` -/
noncomputable def uD9 : Fin 3 → ℝ := ![0, 12 / 1000, 26 / 1000]
/-- the dense vertex tolerance -/
noncomputable def δD9 (b : Fin 3) : ℝ := θk (2 ^ 19) + σD9 b + x0k (2 ^ 19) + uD9 b
/-- the dense colour tolerance -/
noncomputable def γD9 (N : ℕ) (b : Fin 3) : ℝ :=
  cE (3 / ((2 ^ 19 : ℕ) : ℝ)) (9 / 100) (x0k (2 ^ 19)) (mD9 b) (uD9 b) + 14 / 2 ^ N
/-- the dense cuts -/
noncomputable def τD9 : Fin 3 → ℝ := brτD (1 / 500) (9 / 50) (9 / 50)
/-- the dense cover bounds -/
noncomputable def sD9 : Fin 3 → ℝ := ![401 / 100, 205 / 100, 208 / 100]

/-- the root numerics at the critical-step threshold `3A` (`A ≥ 2^N, Δ₁, 400`) -/
theorem econstsD9 (N A Δ₁ : ℕ) (h1 : 2 ^ N ≤ A) (h2 : Δ₁ ≤ A) (h3 : 400 ≤ A) (hl : 100 ≤ Δ₁) :
    EConstsD (3 * A) (2 ^ 19) Δ₁ N (9 / 100) (1 / 500) (9 / 50) (9 / 50) (12 / 1000)
      (26 / 1000) wD19 (3 / 100) (13 / 100) (33 / 1000) δD9 (γD9 N) := by
  have hP : (0 : ℝ) < 2 ^ N := by positivity
  have hl' : (100 : ℝ) ≤ Δ₁ := by exact_mod_cast hl
  refine ⟨by norm_num, by omega, by omega, by omega, by linarith, by unfold wD19; ring, ?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, le_rfl⟩
    all_goals
      try simp only [δD9, σD9, uD9, mD9, cE, θk, x0k, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat]
      norm_num

theorem covokD9 (N : ℕ) (hN : 20 ≤ N) (b : Fin 3) : CovOKD (δD9 b) (γD9 N b) (sD9 b) (brkD b) := by
  have hP : (2 : ℝ) ^ 20 ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
  have hε0 : (0 : ℝ) ≤ 14 / 2 ^ N := by positivity
  have hε1 : (14 : ℝ) / 2 ^ N ≤ 14 / 2 ^ 20 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hP
  norm_num at hε1
  fin_cases b <;>
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [δD9, γD9, sD9, σD9, uD9, mD9, cE, θk, x0k, brkD, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    norm_num <;>
    first
    | linarith
    | (rw [div_le_iff₀ (by norm_num)]; linarith)
    | (rw [le_sub_iff_add_le, div_le_iff₀ (by norm_num)] <;> linarith)
    | (rw [sub_nonneg, div_le_iff₀ (by norm_num)]; linarith)

/-! ### The glue's rows for the dense branches (`k = 2^19`; `g ≤ 2^-27`) -/

set_option maxHeartbeats 1000000 in
/-- **dense branch 0** (one cell, `L = 7`): `cap_V = .093Δ`, `cap_C = 1.4·10⁻⁴Δ`, `h* = λ = .001Δ`;
`eB ≤ .0029`, work `≤ 1.32·10⁻⁴` -/
theorem absEB_dd0 {N : ℕ} (hN : 80 ≤ N) {δ τ γ s g eX eB eR eP a : ℝ} {gD nA : ℕ → ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 52 / 10 ^ 7) (hτ : 1 / 500 ≤ τ) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 1641 / 10 ^ 8) (hs0 : 0 ≤ s) (hs : s ≤ 401 / 100)
    (hg0 : 0 ≤ g) (hg : g ≤ 1 / 2 ^ 27) (hX0 : 0 ≤ eX) (hX : eX ≤ 10 * (1 / 2 ^ 27))
    (hB0 : 0 ≤ eB) (hB : eB ≤ 29 / 10 ^ 4) (hR0 : 0 ≤ eR) (hP0 : 0 ≤ eP)
    (ht : tG 7 g eR eP ≤ 132 / 10 ^ 6)
    (hgD : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ gD Δ ∧ gD Δ ≤ g * Δ)
    (hnA : ∀ Δ : ℕ, 2 ^ N ≤ Δ → nA Δ ≤ a * (Δ : ℝ) ^ 2) (hF : T4FSet.FExpA N gD a 16 eB eX eR eP) :
    Cut.AbsEBn N δ τ γ s gD nA (fun Δ => 93 / 1000 * Δ) (fun Δ => 14 / 10 ^ 5 * Δ)
      (fun Δ => 132 / 10 ^ 6 * (Δ : ℝ) ^ 2) := by
  have hBox : BoxC 16 7 1 (52 / 10 ^ 7) (1 / 500) (1641 / 10 ^ 8) (401 / 100) (1 / 2 ^ 27)
      (10 * (1 / 2 ^ 27)) (29 / 10 ^ 4) (132 / 10 ^ 6) (93 / 1000) (14 / 10 ^ 5) (1 / 1000) (1 / 1000)
      (201 / 100) := by
    refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [epsG]
  have hC := glueC_of_box hBox hδ0 hδ hτ hγ0 hγ hs0 hs hg0 hg hX0 hX hB0 hB hR0 hP0 ht
  exact absEBn_mono (absEBn_of_glue hN hC hgD hnA hF) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun Δ => mul_le_mul_of_nonneg_right ht (sq_nonneg _))

set_option maxHeartbeats 1000000 in
/-- **dense branch 1** (two cells, `L = 7`): `cap_V = .086Δ`, `cap_C = .01Δ`, `h* = .021Δ`;
`eB ≤ .00339`, work `≤ 1.8·10⁻⁴` -/
theorem absEB_dd1 {N : ℕ} (hN : 80 ≤ N) {δ τ γ s g eX eB eR eP a : ℝ} {gD nA : ℕ → ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1020052 / 10 ^ 7) (hτ : 9 / 50 ≤ τ) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 118565 / 10 ^ 7) (hs0 : 0 ≤ s) (hs : s ≤ 205 / 100)
    (hg0 : 0 ≤ g) (hg : g ≤ 1 / 2 ^ 27) (hX0 : 0 ≤ eX) (hX : eX ≤ 10 * (1 / 2 ^ 27))
    (hB0 : 0 ≤ eB) (hB : eB ≤ 339 / 10 ^ 5) (hR0 : 0 ≤ eR) (hP0 : 0 ≤ eP)
    (ht : tG 7 g eR eP ≤ 180 / 10 ^ 6)
    (hgD : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ gD Δ ∧ gD Δ ≤ g * Δ)
    (hnA : ∀ Δ : ℕ, 2 ^ N ≤ Δ → nA Δ ≤ a * (Δ : ℝ) ^ 2) (hF : T4FSet.FExpA N gD a 16 eB eX eR eP) :
    Cut.AbsEBn N δ τ γ s gD nA (fun Δ => 86 / 1000 * Δ) (fun Δ => 1 / 100 * Δ)
      (fun Δ => 180 / 10 ^ 6 * (Δ : ℝ) ^ 2) := by
  have hBox : BoxC 16 7 1 (1020052 / 10 ^ 7) (9 / 50) (118565 / 10 ^ 7) (205 / 100) (1 / 2 ^ 27)
      (10 * (1 / 2 ^ 27)) (339 / 10 ^ 5) (180 / 10 ^ 6) (86 / 1000) (1 / 100) (21 / 1000)
      (1020052 / 10 ^ 7) (110 / 100) := by
    refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [epsG]
  have hC := glueC_of_box hBox hδ0 hδ hτ hγ0 hγ hs0 hs hg0 hg hX0 hX hB0 hB hR0 hP0 ht
  exact absEBn_mono (absEBn_of_glue hN hC hgD hnA hF) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun Δ => mul_le_mul_of_nonneg_right ht (sq_nonneg _))

set_option maxHeartbeats 1000000 in
/-- **dense branch 2** (exchanged pair, `L = 7`): `cap_V = .086Δ`, `cap_C = .005Δ`, `h* = .0365Δ`;
`eB ≤ .00339`, work `≤ 1.8·10⁻⁴` -/
theorem absEB_dd2 {N : ℕ} (hN : 80 ≤ N) {δ τ γ s g eX eB eR eP a : ℝ} {gD nA : ℕ → ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1160052 / 10 ^ 7) (hτ : 9 / 50 ≤ τ) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 253365 / 10 ^ 7) (hs0 : 0 ≤ s) (hs : s ≤ 208 / 100)
    (hg0 : 0 ≤ g) (hg : g ≤ 1 / 2 ^ 27) (hX0 : 0 ≤ eX) (hX : eX ≤ 10 * (1 / 2 ^ 27))
    (hB0 : 0 ≤ eB) (hB : eB ≤ 339 / 10 ^ 5) (hR0 : 0 ≤ eR) (hP0 : 0 ≤ eP)
    (ht : tG 7 g eR eP ≤ 180 / 10 ^ 6)
    (hgD : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ gD Δ ∧ gD Δ ≤ g * Δ)
    (hnA : ∀ Δ : ℕ, 2 ^ N ≤ Δ → nA Δ ≤ a * (Δ : ℝ) ^ 2) (hF : T4FSet.FExpA N gD a 16 eB eX eR eP) :
    Cut.AbsEBn N δ τ γ s gD nA (fun Δ => 86 / 1000 * Δ) (fun Δ => 5 / 1000 * Δ)
      (fun Δ => 180 / 10 ^ 6 * (Δ : ℝ) ^ 2) := by
  have hBox : BoxC 16 7 1 (1160052 / 10 ^ 7) (9 / 50) (253365 / 10 ^ 7) (208 / 100) (1 / 2 ^ 27)
      (10 * (1 / 2 ^ 27)) (339 / 10 ^ 5) (180 / 10 ^ 6) (86 / 1000) (5 / 1000) (365 / 10 ^ 4)
      (1160052 / 10 ^ 7) (112 / 100) := by
    refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [epsG]
  have hC := glueC_of_box hBox hδ0 hδ hτ hγ0 hγ hs0 hs hg0 hg hX0 hX hB0 hB hR0 hP0 ht
  exact absEBn_mono (absEBn_of_glue hN hC hgD hnA hF) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun Δ => mul_le_mul_of_nonneg_right ht (sq_nonneg _))

/-! ### The packing reserve bounds per branch -/

lemma gDH_leK {K b g : ℝ} (hK0 : 0 ≤ K) (hbg : 4 * (K / 640 * b) ≤ g) {Δ : ℕ} (hp0 : 0 ≤ pE Δ)
    (hp : pE Δ ≤ b) : gDH K Δ ≤ g * Δ := by
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  unfold gDH pH
  have h1 : K / 640 * pE Δ ≤ K / 640 * b := mul_le_mul_of_nonneg_left hp (by positivity)
  have : 4 * (K / 640 * pE Δ) ≤ g := le_trans (by linarith) hbg
  have := mul_le_mul_of_nonneg_right this hΔ0
  linarith

/-- the dense arc count `nAHD ≤ (4/3)(3 + 3/400 + 1/100) pH Δ²` for `Δ ≥ 400` -/
lemma nAHD_leK {K b a : ℝ} (hK0 : 0 ≤ K)
    (hba : 4 / 3 * (3 + 3 / 400 + 1 / 100) * (K / 640 * b) ≤ a) {Δ : ℕ} (hΔ : 400 ≤ Δ)
    (hp0 : 0 ≤ pE Δ) (hp : pE Δ ≤ b) : nAHD K Δ ≤ a * (Δ : ℝ) ^ 2 := by
  have hΔr : (400 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔ2 : (0 : ℝ) ≤ (Δ : ℝ) ^ 2 := sq_nonneg _
  have hq0 : 0 ≤ K / 640 * pE Δ := by positivity
  have h1 : K / 640 * pE Δ ≤ K / 640 * b := mul_le_mul_of_nonneg_left hp (by positivity)
  unfold nAHD pH
  have hV : 3 / 2 * (2 * (Δ : ℝ) + 2) * Δ ≤ (3 + 3 / 400) * (Δ : ℝ) ^ 2 := by nlinarith
  have k1 : K / 640 * pE Δ * (3 / 2 * (2 * (Δ : ℝ) + 2) * Δ) ≤
      K / 640 * pE Δ * ((3 + 3 / 400) * (Δ : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hV hq0
  have e : 4 / 3 * (K / 640 * pE Δ * ((3 + 3 / 400) * (Δ : ℝ) ^ 2) + K / 640 * pE Δ * (Δ : ℝ) ^ 2 / 100) =
      (4 / 3 * (3 + 3 / 400 + 1 / 100) * (K / 640 * pE Δ)) * (Δ : ℝ) ^ 2 := by ring
  have k2 : (4 / 3 * (3 + 3 / 400 + 1 / 100) * (K / 640 * pE Δ)) * (Δ : ℝ) ^ 2 ≤ a * (Δ : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (by nlinarith) hba) hΔ2
  nlinarith

lemma pE_nonneg' {N : ℕ} (hN : 80 ≤ N) {Δ : ℕ} (hΔ : 2 ^ N ≤ Δ) : 0 ≤ pE Δ := by
  have h80 : 2 ^ 80 ≤ Δ := le_trans (Nat.pow_le_pow_right (by norm_num) hN) hΔ
  have hx := OverfullExplicit.Palette.Bridges.Pal.log_ge h80
  exact (pE_posx h80 (x₀ := 1) (by push_cast at hx; linarith) le_rfl).le

/-! ### The budgets of the dense rows -/

/-- the vertex caps `.093, .086, .086` -/
def rVD9 (b : Fin 3) (Δ : ℕ) : ℝ := (![93 / 1000, 86 / 1000, 86 / 1000] : Fin 3 → ℝ) b * Δ
/-- the colour caps `1.4·10⁻⁴, .01, .005` -/
def rCD9 (b : Fin 3) (Δ : ℕ) : ℝ := (![14 / 10 ^ 5, 1 / 100, 5 / 1000] : Fin 3 → ℝ) b * Δ
/-- the work `1.32·10⁻⁴, 1.8·10⁻⁴, 1.8·10⁻⁴` -/
def rTD9 (b : Fin 3) (Δ : ℕ) : ℝ := (![132 / 10 ^ 6, 180 / 10 ^ 6, 180 / 10 ^ 6] : Fin 3 → ℝ) b * (Δ : ℝ) ^ 2

/-- the per-branch reserve constant `K = 126, 172, 172` -/
def KD9 : Fin 3 → ℝ := ![126, 172, 172]
/-- the per-branch arc bound `a = 3.95·10⁻⁹, 5.4·10⁻⁹, 5.4·10⁻⁹` -/
def aD9 : Fin 3 → ℝ := ![395 / 10 ^ 11, 54 / 10 ^ 10, 54 / 10 ^ 10]
/-- the per-branch `eB` cap -/
def eBD9 : Fin 3 → ℝ := ![29 / 10 ^ 4, 339 / 10 ^ 5, 339 / 10 ^ 5]
/-- the per-branch work cap -/
def tD9 : Fin 3 → ℝ := ![132 / 10 ^ 6, 180 / 10 ^ 6, 180 / 10 ^ 6]
/-- the per-branch `F` threshold `h₀ = 1.6·10⁻⁴, 1.88·10⁻⁴, 1.88·10⁻⁴` -/
def h0D9 : Fin 3 → ℝ := ![160 / 10 ^ 6, 188 / 10 ^ 6, 188 / 10 ^ 6]
/-- the expansion `κ/Δ` -/
def kD9 : Fin 3 → ℝ := ![93 / 10 ^ 5, 33 / 100, 32 / 100]

/-- `pE ≤ 4636 / 10 ^ 12` at `Δ ≥ 2^92` -/
lemma pE_le_92d {Δ : ℕ} (hΔ : 2 ^ 92 ≤ Δ) : pE Δ ≤ 4636 / 10 ^ 12 :=
  pE_le_of_sq (by norm_num) hΔ (by norm_num) (by norm_num)

lemma gDH_92d (b : Fin 3) : ∀ Δ : ℕ, 2 ^ 92 ≤ Δ → 0 ≤ gDH (KD9 b) Δ ∧ gDH (KD9 b) Δ ≤ 1 / 2 ^ 27 * Δ := by
  intro Δ h
  have hp0 := pE_nonneg' (N := 92) (by norm_num) h
  have hK0 : 0 ≤ KD9 b := by fin_cases b <;> simp [KD9]
  refine ⟨by unfold gDH pH; exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hK0 (by norm_num)) hp0)) (Nat.cast_nonneg _), gDH_leK hK0 ?_ hp0 (pE_le_92d h)⟩
  fin_cases b <;> simp [KD9] <;> norm_num

set_option maxHeartbeats 4000000 in
/-- **the three dense absorbers at `N = 92`** with the packing reserve (`K = 126, 172, 172`; arc count
`nAHD`): the flow absorber's `fExpA16` (μ = 16) with `g = 2^-27`, `h₀ = 1.6·10⁻⁴, 1.88·10⁻⁴` -/
theorem absEBn_d92 : ∀ b : Fin 3, Cut.AbsEBn 92 (δD9 b) (τD9 b) (γD9 92 b) (sD9 b) (gDH (KD9 b))
    (nAHD (KD9 b)) (rVD9 b) (rCD9 b) (rTD9 b) := by
  have hg := gDH_92d
  have hn : ∀ b : Fin 3, ∀ Δ : ℕ, 2 ^ 92 ≤ Δ → nAHD (KD9 b) Δ ≤ aD9 b * (Δ : ℝ) ^ 2 := by
    intro b Δ h
    have hp0 := pE_nonneg' (N := 92) (by norm_num) h
    have hK0 : 0 ≤ KD9 b := by fin_cases b <;> simp [KD9]
    refine nAHD_leK hK0 ?_ (le_trans (by norm_num) h) hp0 (pE_le_92d h)
    fin_cases b <;> simp [KD9, aD9] <;> norm_num
  have hF : ∀ b : Fin 3, T4FSet.FExpA 92 (gDH (KD9 b)) (aD9 b) 16
      (T4FSet.eBF (3 / 2 * aD9 b) (1 / 2 ^ 27) (h0D9 b) (1 / 2 ^ 92)) (T4FSet.eXF (1 / 2 ^ 27))
      (T4FSet.eRF (3 / 2 * aD9 b) (1 / 2 ^ 27) (h0D9 b) (1 / 2 ^ 92))
      (T4FSet16.ePF16 (3 / 2 * aD9 b) (1 / 2 ^ 27) (h0D9 b) (1 / 2 ^ 92)) := fun b =>
    T4FSet16.fExpA16 92 (gDH (KD9 b)) (1 / 2 ^ 27) (aD9 b) (h0D9 b)
      (by fin_cases b <;> simp [h0D9]) (by fin_cases b <;> simp [aD9] <;> norm_num) (hg b)
  intro b
  fin_cases b
  · refine absEBn_mono (absEB_dd0 (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) le_rfl
      (by unfold T4FSet.eXF; norm_num) (by unfold T4FSet.eXF; norm_num)
      (by unfold T4FSet.eBF aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]) (by unfold T4FSet.eBF aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons])
      (by unfold T4FSet.eRF aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]) (by unfold T4FSet16.ePF16 aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons])
      (by unfold tG T4FSet.eRF T4FSet16.ePF16 aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]) (hg 0) (hn 0) (hF 0))
      (fun Δ => by simp [rVD9]) (fun Δ => by simp [rCD9]) (fun Δ => by simp [rTD9]) <;>
    simp only [δD9, γD9, sD9, τD9, brτD, σD9, uD9, mD9, cE, θk, x0k, KD9, aD9, eBD9, tD9, h0D9, kD9,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Nat.cast_pow,
      Nat.cast_ofNat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> norm_num
  · refine absEBn_mono (absEB_dd1 (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) le_rfl
      (by unfold T4FSet.eXF; norm_num) (by unfold T4FSet.eXF; norm_num)
      (by unfold T4FSet.eBF aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]) (by unfold T4FSet.eBF aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons])
      (by unfold T4FSet.eRF aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]) (by unfold T4FSet16.ePF16 aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons])
      (by unfold tG T4FSet.eRF T4FSet16.ePF16 aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]) (hg 1) (hn 1) (hF 1))
      (fun Δ => by simp [rVD9]) (fun Δ => by simp [rCD9]) (fun Δ => by simp [rTD9]) <;>
    simp only [δD9, γD9, sD9, τD9, brτD, σD9, uD9, mD9, cE, θk, x0k, KD9, aD9, eBD9, tD9, h0D9, kD9,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Nat.cast_pow,
      Nat.cast_ofNat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> norm_num
  · refine absEBn_mono (absEB_dd2 (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) le_rfl
      (by unfold T4FSet.eXF; norm_num) (by unfold T4FSet.eXF; norm_num)
      (by unfold T4FSet.eBF aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]) (by unfold T4FSet.eBF aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons])
      (by unfold T4FSet.eRF aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]) (by unfold T4FSet16.ePF16 aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons])
      (by unfold tG T4FSet.eRF T4FSet16.ePF16 aD9 h0D9; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]) (hg 2) (hn 2) (hF 2))
      (fun Δ => by simp [rVD9]) (fun Δ => by simp [rCD9]) (fun Δ => by simp [rTD9]) <;>
    simp only [δD9, γD9, sD9, τD9, brτD, σD9, uD9, mD9, cE, θk, x0k, KD9, aD9, eBD9, tD9, h0D9, kD9,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Nat.cast_pow,
      Nat.cast_ofNat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> norm_num

open OverfullExplicit.AsmWrap OverfullExplicit.AsmWrap.Assembly in
set_option maxHeartbeats 4000000 in
/-- **the dense palettes at `N = 92`** (log floor `x₀ = 63`) -/
theorem palD94 : ∀ b : Fin 3, Cut.PalED 92 (δD9 b) (τD9 b) (γD9 92 b) (sD9 b) := by
  have hA := absEBn_d92
  have hg : ∀ b : Fin 3, ∀ Δ : ℕ, 2 ^ 92 ≤ Δ → gDH (KD9 b) Δ ≤ 1 / 2 ^ 27 * Δ :=
    fun b Δ h => (gDH_92d b Δ h).2
  intro b
  fin_cases b
  · refine palED_of_absEBnHDx (N := 92) (x₀ := 63) (κm := 99 / 100) (g := 1 / 2 ^ 27) (ρV := 93 / 1000)
      (ρC := 14 / 10 ^ 5) (ρT := 132 / 10 ^ 6) (k := 93 / 10 ^ 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ (hA 0) (hg 0)
      (fun Δ _ => ⟨by simp [rVD9] <;> positivity, by simp [rVD9], by simp [rCD9] <;> positivity, by simp [rCD9],
        by simp [rTD9]⟩) (fun Δ _ => by simp [rTD9] <;> positivity) ?_ ?_ ?_ ?_ ?_ (Or.inl ⟨?_, ?_⟩) ?_ ?_ ?_ ?_ <;>
    (try simp only [δD9, γD9, sD9, τD9, brτD, σD9, uD9, mD9, cE, θk, x0k, KD9, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;> norm_num
  · refine palED_of_absEBnHDx (N := 92) (x₀ := 63) (κm := 73 / 100) (g := 1 / 2 ^ 27) (ρV := 86 / 1000)
      (ρC := 1 / 100) (ρT := 180 / 10 ^ 6) (k := 33 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ (hA 1) (hg 1)
      (fun Δ _ => ⟨by simp [rVD9] <;> positivity, by simp [rVD9], by simp [rCD9] <;> positivity, by simp [rCD9],
        by simp [rTD9]⟩) (fun Δ _ => by simp [rTD9] <;> positivity) ?_ ?_ ?_ ?_ ?_ (Or.inr ?_) ?_ ?_ ?_ ?_ <;>
    (try simp only [δD9, γD9, sD9, τD9, brτD, σD9, uD9, mD9, cE, θk, x0k, KD9, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;> norm_num
  · refine palED_of_absEBnHDx (N := 92) (x₀ := 63) (κm := 73 / 100) (g := 1 / 2 ^ 27) (ρV := 86 / 1000)
      (ρC := 5 / 1000) (ρT := 180 / 10 ^ 6) (k := 32 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_ (hA 2) (hg 2)
      (fun Δ _ => ⟨by simp [rVD9] <;> positivity, by simp [rVD9], by simp [rCD9] <;> positivity, by simp [rCD9],
        by simp [rTD9]⟩) (fun Δ _ => by simp [rTD9] <;> positivity) ?_ ?_ ?_ ?_ ?_ (Or.inr ?_) ?_ ?_ ?_ ?_ <;>
    (try simp only [δD9, γD9, sD9, τD9, brτD, σD9, uD9, mD9, cE, θk, x0k, KD9, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Nat.cast_pow, Nat.cast_ofNat,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;> norm_num

/-- `PalED` gives the dense root's `PalTolEsD` -/
theorem palTolEsD_of_palED {N : ℕ} {δ τ γ s : ℝ} (h : Cut.PalED N δ τ γ s) : PalTolEsD N δ τ γ s :=
  fun V _ _ H _ Δ P bip side hN hV hV2 hbip hcut hW hP hcol =>
    h V H Δ P bip side hN hV hV2 hbip hcut hW hP hcol

/-! ### The headlines -/

/-- **The 1-factorization conjecture for `2n ≥ 2^94`** (D5 root at
`A = Δ₁ = 48·150000·2^70`, switching constant `C = 150000` with helper factor `25/6`, dense palette for
cells `|V| ≤ 2Δ + 2` at `N = 92`; unconditional). -/
theorem one_factorization_94 (n d : ℕ) (hd : 2 * ((n + 1) / 2) - 1 ≤ d) (hN : 2 ^ 94 ≤ 2 * n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    Nonempty (G.lineGraph.Coloring (Fin d)) :=
  oneFactor_generalD (by norm_num)
    (largeBD_EcAD (A := 48 * 150000 * 2 ^ 70) (N := 92) (by norm_num) (by norm_num)
      OverfullExplicit.Final.hV (defThmK_of_quartic (by norm_num) (by norm_num)) partitionThmE_dense19
      (OverfullExplicit.Leaves.RepairA.repairRect_E_P3
        (OverfullExplicit.Leaves.Repair.RepairD.main_r4 OverfullExplicit.Leaves.Circuits.C5_site
          OverfullExplicit.Leaves.B1.B1.main))
      OverfullExplicit.Final.hB (fun b => palTolEsD_of_palED (palD94 b))
      (econstsD9 92 _ _ (by norm_num) le_rfl (by norm_num) (by norm_num)) (covokD9 92 (by norm_num)))
    n d hd hN G hG

end

end OverfullExplicit.Palette.AbsGlue.DN
