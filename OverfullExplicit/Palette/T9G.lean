import OverfullExplicit.Palette.T9Eq
import OverfullExplicit.Palette.Freedman

/-!
# T9G: the edge-weight Freedman martingale, parametric

The equalized process of `T9Eq` (`KK`, `GoodS`, `pS`, with `m := D`) is analysed with the
Freedman tails of `Freedman.lean` instead of `eq_core`'s crude ones.  Everything is parametric:

* `ω`: weight bound `w ≤ ω / D` (`WMax`);
* `kc`: the number of edges of a triangle that can share a triangle with a given edge
  (`Geo 𝒯 kc`; `kc = 3` always (`geo_three`), `kc = 2` for graph systems), so the
  raw loss is `ℓ / D` with `ℓ = kc ω` (`loss_le`);
* `ρ`: `a ≤ ρ s_T` (the stop multiple is `1/ρ`: C stops at `2a`, G at `5a`);
* `c`: the drift compensator (`c ≥ ω` and `c ≥ 2 q D`);
* `V0`, `M0`: the per-step variance and increment constants (`EConst`);
* `b0`, `δ`: the Bernstein increment bound and the compensator loss.

The edge exponent is `XE = (1 - δ)² a² D / (2 bk(b0) V0)` (`pr_bad_G`).
-/

namespace OverfullExplicit.Palette.T9G

open Finset OverfullExplicit.Palette.T9 OverfullExplicit.Palette.T9Eq
open OverfullExplicit.Palette.Freedman

/-! ## Weights, pairs and raw losses -/

section Loss
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {m : ℝ}

/-- The sharp weight bound `w ≤ ω / D`. -/
def WMax (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (D ω : ℝ) : Prop := ∀ f ∈ 𝒯, w f ≤ ω / D

/-- At most `kc` edges of any triangle share a triangle with a given edge `e` (other than `e`).
`kc = 3` always; `kc = 2` when the system comes from a graph (G1). -/
def Geo (𝒯 : Finset (Finset α)) (kc : ℕ) : Prop :=
  ∀ e, ∀ f ∈ 𝒯, (f.filter (fun g => g ≠ e ∧ ∃ f' ∈ 𝒯, e ∈ f' ∧ g ∈ f')).card ≤ kc

theorem pair_weightG (hS : Sys 𝒯 w N m) {D ω : ℝ} (hW : WMax 𝒯 w D ω) (hω : 0 ≤ ω)
    (hD : 0 < D) {g h : α} (hgh : g ≠ h) :
    ∑ f ∈ 𝒯 with (g ∈ f ∧ h ∈ f), w f ≤ ω / D := by
  by_cases hex : ∃ f0 ∈ 𝒯, g ∈ f0 ∧ h ∈ f0
  · obtain ⟨f0, hf0, hg0, hh0⟩ := hex
    have : 𝒯.filter (fun f => g ∈ f ∧ h ∈ f) = {f0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hg, hh⟩; exact hS.lin f hf f0 hf0 g h hgh hg hh hg0 hh0
      · rintro rfl; exact ⟨hf0, hg0, hh0⟩
    rw [this, Finset.sum_singleton]; exact hW f0 hf0
  · have : 𝒯.filter (fun f => g ∈ f ∧ h ∈ f) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro f hf hc; exact hex ⟨f, hf, hc⟩
    rw [this, Finset.sum_empty]; positivity

/-- The loss at `e` from killing `S` is at most `ω / D` per edge of `S` that shares a triangle
with `e`. -/
theorem Dk_le_geo (hS : Sys 𝒯 w N m) {D ω : ℝ} (hW : WMax 𝒯 w D ω) (hω : 0 ≤ ω) (hD : 0 < D)
    (L S : Finset α) (e : α) :
    Dk 𝒯 w L e S ≤
      (S.filter (fun g => g ≠ e ∧ ∃ f' ∈ 𝒯, e ∈ f' ∧ g ∈ f')).card * (ω / D) := by
  classical
  have h1 : Dk 𝒯 w L e S ≤ ∑ g ∈ S, ∑ f ∈ 𝒯 with (e ∈ f ∧ f.erase e ⊆ L),
      w f * (if g ∈ f.erase e then 1 else 0) := by
    unfold Dk
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun f hf => ?_
    have hw := hS.w0 f (Finset.mem_filter.mp hf).1
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hw
    split_ifs with hd
    · exact Finset.sum_nonneg fun g _ => by split_ifs <;> norm_num
    · rw [Finset.not_disjoint_iff] at hd
      obtain ⟨g, hg1, hg2⟩ := hd
      have := Finset.single_le_sum (f := fun g => if g ∈ f.erase e then (1:ℝ) else 0)
        (fun g _ => by split_ifs <;> norm_num) hg2
      simpa [hg1] using this
  refine h1.trans ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hP : g ≠ e ∧ ∃ f' ∈ 𝒯, e ∈ f' ∧ g ∈ f'
  · rw [if_pos hP]
    push_cast
    rw [one_mul]
    refine le_trans ?_ (pair_weightG hS hW hω hD (Ne.symm hP.1))
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun f hf => ?_
    have hw := hS.w0 f hf
    by_cases c2 : e ∈ f ∧ g ∈ f
    · rw [if_pos c2]
      split_ifs <;> simp [hw]
    · rw [if_neg c2]
      by_cases he : e ∈ f
      · have : g ∉ f.erase e := fun hc => c2 ⟨he, Finset.mem_of_mem_erase hc⟩
        simp [this]
      · simp [he]
  · rw [if_neg hP]
    push_cast
    rw [zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun f hf => ?_)
    obtain ⟨hf1, hef, -⟩ := Finset.mem_filter.mp hf
    by_cases hg : g ∈ f.erase e
    · exact absurd ⟨Finset.ne_of_mem_erase hg, f, hf1, hef, Finset.mem_of_mem_erase hg⟩ hP
    · simp [hg]

theorem rwt_pairG (hS : Sys 𝒯 w N m) {D ω : ℝ} (hW : WMax 𝒯 w D ω) (hω : 0 ≤ ω) (hD : 0 < D)
    (q den : ℝ) (hq : 0 ≤ q) (hden : 0 < den) (L : Finset α) {g h : α} (hgh : g ≠ h) :
    ∑ b, rwt 𝒯 w q den L b * (if g ∈ ks (some b) ∧ h ∈ ks (some b) then 1 else 0)
      ≤ q / den * (ω / D) := by
  have hrs := rwt_sum (𝒯 := 𝒯) (w := w) q den L
    (fun ev => if g ∈ ks ev ∧ h ∈ ks ev then 1 else 0)
  beta_reduce at hrs
  rw [hrs]
  have h2 : ∑ e ∈ L, q * (1 - Aw 𝒯 w L e / den)
      * (if g ∈ ks (some (Sum.inr e)) ∧ h ∈ ks (some (Sum.inr e)) then (1:ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [ks, Finset.mem_singleton]
    rw [if_neg (fun hc => hgh (hc.1.trans hc.2.symm)), mul_zero]
  rw [h2, add_zero]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hq hden.le)
  refine le_trans ?_ (pair_weightG hS hW hω hD hgh)
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨hf.1, hf.2.2⟩
  · intro f hf _
    exact hS.w0 f (Finset.mem_filter.mp hf).1

/-- `pe_oneStep` with the sharp pair bound `q / den · ω / D`. -/
theorem pe_oneStepG (hS : Sys 𝒯 w N m) {D ω : ℝ} (hW : WMax 𝒯 w D ω) (hω : 0 ≤ ω) (hD : 0 < D)
    (q den : ℝ) (hq : 0 ≤ q) (hden : 0 < den) (L : Finset α)
    (hA : ∀ e ∈ L, Aw 𝒯 w L e ≤ den) (hL : q * L.card ≤ 1) :
    OneStep 𝒯 L q (q / den * (ω / D)) (pe 𝒯 w q den L) := by
  have h := pe_oneStep hS q den hq hden L hA hL
  refine ⟨h.nonneg, h.sum_one, h.death, ?_, h.supp, h.tks⟩
  intro g h' hgh
  rw [pe_sum]
  simp only [ks, Finset.notMem_empty, false_and, if_false, mul_zero, zero_add]
  exact rwt_pairG hS hW hω hD q den hq hden L hgh

end Loss

/-! ## The edge-weight step -/

section EdgeStep
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {m : ℝ}
variable {L : Finset α} {q ε : ℝ} {p : Ev α → ℝ}

omit [Fintype ι] in
lemma sum_le_of_pos' {ε' : Type*} [Fintype ε'] (p F G : ε' → ℝ) (hp : ∀ e, 0 ≤ p e)
    (h : ∀ e, p e ≠ 0 → F e ≤ G e) : ∑ e, p e * F e ≤ ∑ e, p e * G e := by
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : p e = 0
  · rw [he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h e he) (hp e)

set_option maxHeartbeats 1600000 in
/-- **Moments of the compensated edge weight** `σ (A_e/s² - 1) - c/(D s²)`, with the raw loss `ℓ / D`, `A_e ≤ (1+ρ) s²`, and the constants
`V0 ≥ 2ℓ(1+ρ)(1-q)⁻⁴ + O(q)`, `M0 ≥ ℓ (1-q)⁻² + O(q)`. -/
theorem edge_stepG (hS : Sys 𝒯 w N m) (hp : OneStep 𝒯 L q ε p) (e : α)
    (s σ D ℓ c ρ V0 M0 : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hD : 0 < D) (hDs : 1 ≤ D * s ^ 2)
    (hA : Aw 𝒯 w L e ≤ (1 + ρ) * s ^ 2) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hε : ε * Aw 𝒯 w L e ≤ c * q / D) (hc : 2 * q * D ≤ c)
    (hloss : ∀ ev, p ev ≠ 0 → Dk 𝒯 w L e (ks ev) ≤ ℓ / D) (hℓ : 0 ≤ ℓ)
    (hV : 2 * ℓ * (1 + ρ) + 16 * q * D + 32 * q * c + 4 * q * c ^ 2 ≤ (1 - q) ^ 4 * V0)
    (hM : ℓ + 4 * q * D + 2 * q * c ≤ (1 - q) ^ 2 * M0)
    (hσ : σ = 1 ∨ σ = -1) (ξ : Ev α → ℝ)
    (hξ : ∀ ev, ξ ev = (σ * (Aw 𝒯 w (L \ ks ev) e / ((1 - q) * s) ^ 2 - 1)
        - c / (D * ((1 - q) * s) ^ 2)) - (σ * (Aw 𝒯 w L e / s ^ 2 - 1) - c / (D * s ^ 2))) :
    ∑ ev, p ev * ξ ev ≤ 0 ∧ ∑ ev, p ev * ξ ev ^ 2 ≤ V0 * q / (D * s ^ 2) ∧
    ∀ ev, p ev ≠ 0 → |ξ ev| ≤ M0 / (D * s ^ 2) := by
  have h1q : 0 < 1 - q := by linarith
  have hc0 : 0 ≤ c := by linarith [mul_pos hq0 hD]
  set A := Aw 𝒯 w L e with hAdef
  have hA0 : 0 ≤ A := Aw_nonneg hS.w0 L e
  have hs2 : 0 < s ^ 2 := by positivity
  have hs21 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hA2 : A ≤ 2 * s ^ 2 := by linarith [mul_le_mul_of_nonneg_right hρ1 hs2.le]
  set r := 2 * q - q ^ 2 with hr
  have hr1 : q ≤ r := by rw [hr]; linarith [mul_le_mul_of_nonneg_left hq1 hq0.le]
  have hr2 : r ≤ 2 * q := by rw [hr]; linarith [sq_nonneg q]
  have hr0 : 0 ≤ r := by linarith
  set c1 := 1 / ((1 - q) ^ 2 * s ^ 2) with hc1
  have hc10 : 0 < c1 := by rw [hc1]; positivity
  set κ0 := c * r / D with hκ0
  have hκ00 : 0 ≤ κ0 := by rw [hκ0]; positivity
  have hκ0le : κ0 ≤ 2 * c * q / D := by
    rw [hκ0, div_le_div_iff_of_pos_right hD]; linarith [mul_nonneg hc0 (sq_nonneg q)]
  set Y : Ev α → ℝ := fun ev => Dk 𝒯 w L e (ks ev) with hY
  have hY0 : ∀ ev, 0 ≤ Y ev := fun ev => Dk_nonneg hS.w0 L (ks ev) e
  have hξ' : ∀ ev, ξ ev = c1 * (σ * (A * r - Y ev) - κ0) := by
    intro ev
    rw [hξ ev, Aw_sdiff, hc1, hr, hκ0]
    field_simp
    ring
  obtain ⟨hED1, hED2⟩ := ED_bounds hS hp e
  have hEY : ∑ ev, p ev * Y ev ≤ 2 * q * A := hED2
  have hEY0 : 0 ≤ ∑ ev, p ev * Y ev :=
    Finset.sum_nonneg fun ev _ => mul_nonneg (hp.nonneg ev) (hY0 ev)
  have hsum : ∀ (κ : ℝ) (F : Ev α → ℝ), ∑ ev, p ev * (κ + F ev) = κ + ∑ ev, p ev * F ev := by
    intro κ F
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_one, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · -- the mean
    have e1 : ∑ ev, p ev * ξ ev = c1 * (σ * (A * r - ∑ ev, p ev * Y ev) - κ0) := by
      have : ∀ ev, p ev * ξ ev = c1 * (p ev * ((σ * A * r - κ0) + (-σ) * Y ev)) := by
        intro ev; rw [hξ' ev]; ring
      simp_rw [this]
      rw [← Finset.mul_sum, hsum]
      simp_rw [mul_comm (-σ) _, ← mul_assoc]
      rw [← Finset.sum_mul]
      ring
    rw [e1]
    refine mul_nonpos_of_nonneg_of_nonpos hc10.le ?_
    have hqr : c * q / D ≤ κ0 := by
      rw [hκ0, div_le_div_iff_of_pos_right hD]; linarith [mul_le_mul_of_nonneg_left hr1 hc0]
    rcases hσ with h | h <;> rw [h]
    · have h1 : A * r - ∑ ev, p ev * Y ev ≤ ε * A := by
        have : A * r = 2 * q * A - q ^ 2 * A := by rw [hr]; ring
        have : 0 ≤ q ^ 2 * A := mul_nonneg (sq_nonneg q) hA0
        linarith [hED1]
      linarith
    · have h1 : -1 * (A * r - ∑ ev, p ev * Y ev) ≤ q ^ 2 * A := by
        have : A * r = 2 * q * A - q ^ 2 * A := by rw [hr]; ring
        linarith
      have h2 : q ^ 2 * A ≤ 2 * q ^ 2 := by linarith [mul_le_mul_of_nonneg_left hA2 (sq_nonneg q), mul_le_mul_of_nonneg_left hs21 (sq_nonneg q)]
      have h3 : 2 * q ^ 2 ≤ c * q / D := by
        rw [le_div_iff₀ hD]; linarith [mul_le_mul_of_nonneg_left hc hq0.le]
      linarith
  · -- the second moment
    have hpt : ∀ ev, p ev ≠ 0 → ξ ev ^ 2 ≤ c1 ^ 2 * (A ^ 2 * r ^ 2 + 2 * κ0 * A * r + κ0 ^ 2
        + (ℓ / D + 2 * κ0) * Y ev) := by
      intro ev hev
      have hl := hloss ev hev
      have hy := hY0 ev
      rw [hξ' ev, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hYY : Y ev ^ 2 ≤ ℓ / D * Y ev := by
        have := mul_le_mul_of_nonneg_right hl hy
        linarith
      have hAr : 0 ≤ A * r := mul_nonneg hA0 hr0
      rcases hσ with h | h <;> rw [h] <;> linarith [mul_nonneg hAr hy, mul_nonneg hκ00 hy,
        mul_nonneg hκ00 hAr]
    refine (sum_le_of_pos' p _ _ hp.nonneg hpt).trans ?_
    have e1 : ∑ ev, p ev * (c1 ^ 2 * (A ^ 2 * r ^ 2 + 2 * κ0 * A * r + κ0 ^ 2
        + (ℓ / D + 2 * κ0) * Y ev)) = c1 ^ 2 * ((A ^ 2 * r ^ 2 + 2 * κ0 * A * r + κ0 ^ 2)
        + (ℓ / D + 2 * κ0) * ∑ ev, p ev * Y ev) := by
      have : ∀ ev, p ev * (c1 ^ 2 * (A ^ 2 * r ^ 2 + 2 * κ0 * A * r + κ0 ^ 2
          + (ℓ / D + 2 * κ0) * Y ev)) = c1 ^ 2 * (p ev * ((A ^ 2 * r ^ 2 + 2 * κ0 * A * r
          + κ0 ^ 2) + (ℓ / D + 2 * κ0) * Y ev)) := fun ev => by ring
      simp_rw [this]
      rw [← Finset.mul_sum, hsum]
      congr 2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ev _ => by ring
    rw [e1]
    have hℓD : 0 ≤ ℓ / D + 2 * κ0 := by positivity
    have h2 : (A ^ 2 * r ^ 2 + 2 * κ0 * A * r + κ0 ^ 2) + (ℓ / D + 2 * κ0) * ∑ ev, p ev * Y ev
        ≤ (A ^ 2 * r ^ 2 + 2 * κ0 * A * r + κ0 ^ 2) + (ℓ / D + 2 * κ0) * (2 * q * A) :=
      by linarith [mul_le_mul_of_nonneg_left hEY hℓD]
    -- bound each term by `q s² / D` times its constant
    set B := q * s ^ 2 / D with hB
    have hB0 : 0 < B := by rw [hB]; positivity
    have t1 : A ^ 2 * r ^ 2 ≤ B * (16 * q * D) := by
      have : A ^ 2 * r ^ 2 ≤ (2 * s ^ 2) ^ 2 * (2 * q) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hA0 hA2 2) (pow_le_pow_left₀ hr0 hr2 2) (by positivity)
          (by positivity)
      have e : B * (16 * q * D) = 16 * q ^ 2 * s ^ 2 := by rw [hB]; field_simp
      rw [e]
      have : s ^ 4 ≤ s ^ 2 := by linarith [mul_le_mul_of_nonneg_left hs21 hs2.le]
      linarith [mul_le_mul_of_nonneg_left this (sq_nonneg q)]
    have t2 : ℓ / D * (2 * q * A) ≤ B * (2 * ℓ * (1 + ρ)) := by
      have e : B * (2 * ℓ * (1 + ρ)) = ℓ / D * (2 * q * ((1 + ρ) * s ^ 2)) := by
        rw [hB]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hA hq0.le]) (by positivity)
    have t3 : 2 * κ0 * A * r + 2 * κ0 * (2 * q * A) ≤ B * (32 * q * c) := by
      have h1 : 2 * κ0 * A * r + 2 * κ0 * (2 * q * A) ≤ 2 * κ0 * A * (4 * q) := by
        have := mul_nonneg hκ00 hA0
        linarith [mul_nonneg (sq_nonneg q) this]
      have h2 : 2 * κ0 * A * (4 * q) ≤ 2 * (2 * c * q / D) * (2 * s ^ 2) * (4 * q) := by
        have := mul_le_mul hκ0le hA2 hA0 (by positivity)
        linarith [mul_le_mul_of_nonneg_right this hq0.le]
      have e : B * (32 * q * c) = 2 * (2 * c * q / D) * (2 * s ^ 2) * (4 * q) := by
        rw [hB]; field_simp; ring
      linarith
    have t4 : κ0 ^ 2 ≤ B * (4 * q * c ^ 2) := by
      have h1 : κ0 ^ 2 ≤ (2 * c * q / D) ^ 2 := pow_le_pow_left₀ hκ00 hκ0le 2
      have e : B * (4 * q * c ^ 2) * (D * s ^ 2) = (2 * c * q / D) ^ 2 * D ^ 2 * s ^ 4 := by
        rw [hB]; field_simp; ring
      have h2 : (2 * c * q / D) ^ 2 ≤ B * (4 * q * c ^ 2) := by
        have h3 : (2 * c * q / D) ^ 2 * 1 ≤ (2 * c * q / D) ^ 2 * (D * s ^ 2) :=
          mul_le_mul_of_nonneg_left hDs (sq_nonneg _)
        have h4 : (2 * c * q / D) ^ 2 * (D * s ^ 2) = B * (4 * q * c ^ 2) := by
          rw [hB]; field_simp; ring
        linarith
      linarith
    have hsumB : (A ^ 2 * r ^ 2 + 2 * κ0 * A * r + κ0 ^ 2) + (ℓ / D + 2 * κ0) * (2 * q * A)
        ≤ B * ((1 - q) ^ 4 * V0) := by
      have : B * (16 * q * D) + B * (2 * ℓ * (1 + ρ)) + B * (32 * q * c) + B * (4 * q * c ^ 2)
          ≤ B * ((1 - q) ^ 4 * V0) := by
        have := mul_le_mul_of_nonneg_left hV hB0.le
        linarith
      linarith
    have hfin : c1 ^ 2 * (B * ((1 - q) ^ 4 * V0)) = V0 * q / (D * s ^ 2) := by
      rw [hc1, hB]; field_simp
    calc c1 ^ 2 * ((A ^ 2 * r ^ 2 + 2 * κ0 * A * r + κ0 ^ 2)
          + (ℓ / D + 2 * κ0) * ∑ ev, p ev * Y ev)
        ≤ c1 ^ 2 * (B * ((1 - q) ^ 4 * V0)) :=
          mul_le_mul_of_nonneg_left (h2.trans hsumB) (sq_nonneg _)
      _ = V0 * q / (D * s ^ 2) := hfin
  · -- the increment
    intro ev hev
    have hl := hloss ev hev
    have hy := hY0 ev
    rw [hξ' ev, abs_mul, abs_of_pos hc10]
    have hu : |σ * (A * r - Y ev) - κ0| ≤ 4 * q * s ^ 2 + ℓ / D + 2 * c * q / D := by
      have hAr : A * r ≤ 4 * q * s ^ 2 := by linarith [mul_nonneg (sq_nonneg q) hA0, mul_le_mul_of_nonneg_left hA2 hq0.le]
      have hAr0 : 0 ≤ A * r := mul_nonneg hA0 hr0
      rw [abs_le]
      rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith
    have e : c1 * (4 * q * s ^ 2 + ℓ / D + 2 * c * q / D)
        = (4 * q * s ^ 2 * D + ℓ + 2 * c * q) / ((1 - q) ^ 2 * (D * s ^ 2)) := by
      rw [hc1]; field_simp
    calc c1 * |σ * (A * r - Y ev) - κ0| ≤ c1 * (4 * q * s ^ 2 + ℓ / D + 2 * c * q / D) :=
          mul_le_mul_of_nonneg_left hu hc10.le
      _ = (4 * q * s ^ 2 * D + ℓ + 2 * c * q) / ((1 - q) ^ 2 * (D * s ^ 2)) := e
      _ ≤ ((1 - q) ^ 2 * M0) / ((1 - q) ^ 2 * (D * s ^ 2)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 4 * q * s ^ 2 * D ≤ 4 * q * D := by
            have := mul_le_mul_of_nonneg_left hs21 (by positivity : (0:ℝ) ≤ 4 * q * D)
            linarith
          linarith
      _ = M0 / (D * s ^ 2) := by
          field_simp

end EdgeStep

/-! ## The discard step with the sharp variance `11 q a / m` -/

section WStep
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {m : ℝ}
variable {L : Finset α} {q ε : ℝ} {p : Ev α → ℝ}

/-- `W_step` with the variance `11 q a / m` (the expected number of discards at `v` is
`≤ 10 q a m`, and each step discards at most one edge). -/
theorem W_stepG (hS : Sys 𝒯 w N m) (hp : OneStep 𝒯 L q ε p) (v : ι) (W : Finset α) (i a : ℝ)
    (hq : q = 1 / (16 * m ^ 2)) (hm7 : 7 ≤ m) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hdisc : ∑ ev, p ev * ((dk ev ∩ N v).card : ℝ) ≤ 10 * q * a * m)
    (ξ : Ev α → ℝ)
    (hξ : ∀ ev, ξ ev = (((N v ∩ (W ∪ dk ev)).card : ℝ) / m - 10 * q * a * (i + 1))
        - (((N v ∩ W).card : ℝ) / m - 10 * q * a * i)) :
    ∑ ev, p ev * ξ ev ≤ 0 ∧ ∑ ev, p ev * ξ ev ^ 2 ≤ 11 * q * a / m ∧
    ∀ ev, p ev ≠ 0 → ξ ev ≤ 1 / m := by
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨hmean, -, -⟩ := W_step hS hp v W i a hq ha0 ha1 hdisc ξ hξ
  set Kd : Ev α → ℝ := fun ev => ((dk ev ∩ N v).card : ℝ) with hKd
  have hKd0 : ∀ ev, 0 ≤ Kd ev := fun ev => Nat.cast_nonneg _
  have hKd1 : ∀ ev, Kd ev ≤ 1 := by
    intro ev
    have h1 : (dk ev ∩ N v).card ≤ (dk ev).card := Finset.card_le_card Finset.inter_subset_left
    have h2 : (dk ev).card ≤ 1 := by
      rcases ev with _ | (f | e) <;> simp [dk]
    show ((dk ev ∩ N v).card : ℝ) ≤ 1
    exact_mod_cast h1.trans h2
  set X : Ev α → ℝ := fun ev => ((N v ∩ (W ∪ dk ev)).card : ℝ) / m - ((N v ∩ W).card : ℝ) / m
    with hX
  have hX0 : ∀ ev, 0 ≤ X ev := by
    intro ev
    have : (N v ∩ W).card ≤ (N v ∩ (W ∪ dk ev)).card := Finset.card_le_card (by
      intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢; tauto)
    have : ((N v ∩ W).card : ℝ) ≤ (N v ∩ (W ∪ dk ev)).card := by exact_mod_cast this
    rw [hX]; rw [sub_nonneg]; exact div_le_div_of_nonneg_right this hm0.le
  have hXK : ∀ ev, X ev ≤ Kd ev / m := by
    intro ev
    have h1 : (N v ∩ (W ∪ dk ev)).card ≤ ((N v ∩ W) ∪ (dk ev ∩ N v)).card :=
      Finset.card_le_card (by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢; tauto)
    have h2 := Finset.card_union_le (N v ∩ W) (dk ev ∩ N v)
    have h3 : ((N v ∩ (W ∪ dk ev)).card : ℝ) ≤ ((N v ∩ W).card : ℝ) + Kd ev := by
      show ((N v ∩ (W ∪ dk ev)).card : ℝ) ≤ ((N v ∩ W).card : ℝ) + ((dk ev ∩ N v).card : ℝ)
      exact_mod_cast h1.trans h2
    show ((N v ∩ (W ∪ dk ev)).card : ℝ) / m - ((N v ∩ W).card : ℝ) / m ≤ Kd ev / m
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hm0.le
  have hξX : ∀ ev, ξ ev = X ev - 10 * q * a := by intro ev; rw [hξ ev, hX]; ring
  have h10 : 10 * q * a ≤ 1 / m := by
    rw [hq, le_div_iff₀ hm0]
    have : 10 * (1 / (16 * m ^ 2)) * a * m = 10 * a / (16 * m) := by field_simp
    rw [this, div_le_one (by positivity)]; linarith
  refine ⟨hmean, ?_, fun ev _ => ?_⟩
  · have hpt : ∀ ev, ξ ev ^ 2 ≤ Kd ev / m ^ 2 + (10 * q * a) ^ 2 := by
      intro ev
      rw [hξX ev]
      have h1 := hX0 ev
      have h2 := hXK ev
      have h3 : X ev ^ 2 ≤ Kd ev / m ^ 2 := by
        have : X ev ^ 2 ≤ (Kd ev / m) ^ 2 := pow_le_pow_left₀ h1 h2 2
        have h4 : (Kd ev / m) ^ 2 ≤ Kd ev / m ^ 2 := by
          rw [div_pow]
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith [mul_le_mul_of_nonneg_left (hKd1 ev) (hKd0 ev)]
        linarith
      have h5 : 0 ≤ 10 * q * a := by positivity
      linarith [mul_nonneg h1 h5]
    calc ∑ ev, p ev * ξ ev ^ 2 ≤ ∑ ev, p ev * (Kd ev / m ^ 2 + (10 * q * a) ^ 2) :=
          Finset.sum_le_sum fun ev _ => mul_le_mul_of_nonneg_left (hpt ev) (hp.nonneg ev)
      _ = (1 / m ^ 2) * ∑ ev, p ev * Kd ev + (10 * q * a) ^ 2 := by
          rw [add_comm, ← lin_sum hp ((10 * q * a) ^ 2) (1 / m ^ 2) Kd]
          exact Finset.sum_congr rfl fun ev _ => by ring
      _ ≤ (1 / m ^ 2) * (10 * q * a * m) + (10 * q * a) ^ 2 := by
          gcongr
      _ ≤ 11 * q * a / m := by
          have e1 : (1 / m ^ 2) * (10 * q * a * m) = 10 * q * a / m := by field_simp
          have e2 : (10 * q * a) ^ 2 ≤ q * a / m := by
            have h100 : 100 * q ≤ 1 / m := by
              rw [hq, le_div_iff₀ hm0]
              have : 100 * (1 / (16 * m ^ 2)) * m = 100 / (16 * m) := by field_simp
              rw [this, div_le_one (by positivity)]; linarith
            have h3 : 100 * q * a ≤ 1 / m := by linarith [mul_le_mul_of_nonneg_left ha1 (by linarith : (0:ℝ) ≤ 100 * q)]
            have : (10 * q * a) ^ 2 = (q * a) * (100 * q * a) := by ring
            rw [this, show q * a / m = (q * a) * (1 / m) by ring]
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
          rw [e1]
          have : 10 * q * a / m + q * a / m = 11 * q * a / m := by ring
          linarith
  · rw [hξX ev]
    have := hXK ev
    have h1 : Kd ev / m ≤ 1 / m := div_le_div_of_nonneg_right (hKd1 ev) hm0.le
    have h5 : 0 ≤ 10 * q * a := by positivity
    linarith

end WStep

/-! ## Constants and the chain -/

section Chain
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {D q a : ℝ} {T : ℕ}

/-- The raw loss bound `ℓ / D` for every event (a triangle or at most one edge). -/
def Loss (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (D ℓ : ℝ) : Prop :=
  ∀ (L : Finset α) (e : α) (S : Finset α), (S ∈ 𝒯 ∨ S.card ≤ 1) → Dk 𝒯 w L e S ≤ ℓ / D

/-- `Loss` with `ℓ = kc ω` from `Geo 𝒯 kc` and `w ≤ ω / D`. -/
theorem loss_of_geo {m : ℝ} (hS : Sys 𝒯 w N m) {ω : ℝ} (hW : WMax 𝒯 w D ω) (hω : 0 ≤ ω)
    (hD : 0 < D) {kc : ℕ} (hG : Geo 𝒯 kc) (hkc : 1 ≤ kc) : Loss 𝒯 w D (kc * ω) := by
  classical
  intro L e S hSc
  refine (Dk_le_geo hS hW hω hD L S e).trans ?_
  have hc : (S.filter (fun g => g ≠ e ∧ ∃ f' ∈ 𝒯, e ∈ f' ∧ g ∈ f')).card ≤ kc := by
    rcases hSc with h | h
    · exact hG e _ h
    · exact (Finset.card_filter_le _ _).trans (h.trans hkc)
  have hc' : ((S.filter (fun g => g ≠ e ∧ ∃ f' ∈ 𝒯, e ∈ f' ∧ g ∈ f')).card : ℝ) ≤ kc := by
    exact_mod_cast hc
  have : (0:ℝ) ≤ ω / D := by positivity
  calc _ ≤ (kc : ℝ) * (ω / D) := mul_le_mul_of_nonneg_right hc' this
    _ = kc * ω / D := by ring

/-- **The constants of the edge-weight martingale** (all parametric):
`ω` weight bound, `ℓ` raw loss, `ρ` with `a ≤ ρ s_T` (stop multiple `1/ρ`), `c` compensator,
`V0` variance, `M0` increment, `b0` Bernstein increment bound, `δ` compensator loss. -/
structure EConst (D q a : ℝ) (T : ℕ) (ω ℓ ρ c V0 M0 b0 δ : ℝ) : Prop where
  hω : 0 ≤ ω
  hℓ : 0 ≤ ℓ
  hρ0 : 0 ≤ ρ
  hρ1 : ρ ≤ 1
  haρ : a ≤ ρ * sq q T
  hcω : ω ≤ c
  hcq : 2 * q * D ≤ c
  hV : 2 * ℓ * (1 + ρ) + 16 * q * D + 32 * q * c + 4 * q * c ^ 2 ≤ (1 - q) ^ 4 * V0
  hM : ℓ + 4 * q * D + 2 * q * c ≤ (1 - q) ^ 2 * M0
  hb0 : 0 ≤ b0
  hb1 : b0 ≤ 1
  hbM : (1 - δ) * M0 * ρ ≤ bk b0 * V0 * b0
  hδ0 : 0 ≤ δ
  hδ1 : δ ≤ 1
  hδ : c ≤ δ * (a * sq q T * D)

/-- `∑_{k<j} q / s_k² ≤ 1 / (2 s_j²)`. -/
theorem geom_sum (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (j : ℕ) :
    ∑ k ∈ Finset.range j, q / sq q k ^ 2 ≤ 1 / (2 * sq q j ^ 2) := by
  have h1q : 0 < 1 - q := by linarith
  induction j with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hs : 0 < sq q j := pow_pos h1q j
    rw [sq_succ]
    have key : 1 / (2 * sq q j ^ 2) + q / sq q j ^ 2 ≤ 1 / (2 * ((1 - q) * sq q j) ^ 2) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      have h3 : (1 + 2 * q) * (1 - q) ^ 2 ≤ 1 := by linarith [mul_nonneg (sq_nonneg q) (by linarith : (0:ℝ) ≤ 1 - 2 * q), sq_nonneg q]
      have h4 : 0 < sq q j ^ 2 := by positivity
      have e1 : (1 * sq q j ^ 2 + 2 * sq q j ^ 2 * q) * (2 * ((1 - q) * sq q j) ^ 2)
          = ((1 + 2 * q) * (1 - q) ^ 2) * (2 * sq q j ^ 2 * sq q j ^ 2) := by ring
      have e2 : 1 * (2 * sq q j ^ 2 * sq q j ^ 2) = 1 * (2 * sq q j ^ 2 * sq q j ^ 2) := rfl
      rw [e1]
      have h5 : 0 < 2 * sq q j ^ 2 * sq q j ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right h3 h5.le]
    linarith

/-- The compensated edge weight `σ (A_e / s² - 1) - c / (D s²)`. -/
noncomputable def ZG (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (D q c : ℝ) (T : ℕ) (e : α)
    (b : Bool) (x : St α T) : ℝ :=
  sgn b * (Aw 𝒯 w x.1 e / sq q (ck x) ^ 2 - 1) - c / (D * sq q (ck x) ^ 2)

theorem stepEG (hS : Sys 𝒯 w N D) (hP : Par D q a T) {ω ℓ ρ c V0 M0 b0 δ : ℝ}
    (hW : WMax 𝒯 w D ω) (hl : Loss 𝒯 w D ℓ) (hC : EConst D q a T ω ℓ ρ c V0 M0 b0 δ)
    (x : St α T) (hG : GoodS 𝒯 w N D q a T x) (hT : ck x < T) (e : α) (b : Bool) :
    ∑ ev, pS 𝒯 w q a T x ev * (ZG 𝒯 w D q c T e b (nx T x ev) - ZG 𝒯 w D q c T e b x) ≤ 0 ∧
    ∑ ev, pS 𝒯 w q a T x ev * (ZG 𝒯 w D q c T e b (nx T x ev) - ZG 𝒯 w D q c T e b x) ^ 2
      ≤ V0 * q / (D * sq q (ck x) ^ 2) ∧
    ∀ ev, pS 𝒯 w q a T x ev ≠ 0 →
      |ZG 𝒯 w D q c T e b (nx T x ev) - ZG 𝒯 w D q c T e b x| ≤ M0 / (D * sq q (ck x) ^ 2) := by
  have hm := hS.hm
  have hD0 : 0 < D := by linarith
  obtain ⟨hq0, hq16, -⟩ := par_q hm hP
  obtain ⟨hs0, hs1, has, -, hms, -, hsT⟩ := par_at hm hP hT.le
  set s := sq q (ck x) with hs
  set den := s ^ 2 + a * s with hden
  have ha0 := hP.ha0
  have hden0 : 0 < den := by positivity
  have hA : ∀ e, Aw 𝒯 w x.1 e ≤ den := fun e => by
    have := (abs_le.mp (hG.1 e)).2; rw [hden]; linarith
  have hL : q * x.1.card ≤ 1 := by
    have h1 : (x.1.card : ℝ) ≤ Fintype.card α := by exact_mod_cast Finset.card_le_univ x.1
    have h2 := hS.cardE
    rw [hP.hq] at hq0 ⊢
    have : (1 / (16 * D ^ 2)) * (8 * D ^ 2) = 1 / 2 := by field_simp; norm_num
    linarith [mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0:ℝ) ≤ 1 / (16 * D ^ 2))]
  have hos := pe_oneStepG hS hW hC.hω hD0 q den hq0.le hden0 x.1 (fun e _ => hA e) hL
  have haρs : a ≤ ρ * s := hC.haρ.trans (mul_le_mul_of_nonneg_left hsT hC.hρ0)
  refine edge_stepG hS hos e s (sgn b) D ℓ c ρ V0 M0 hq0 (by linarith) hs0 hs1 hD0
    (by linarith) ?_ hC.hρ0 hC.hρ1 ?_ hC.hcq ?_ hC.hℓ hC.hV hC.hM (sgn_cases b) _
    (fun ev => by simp only [ZG, ck_nx hT, sq_succ]; rfl)
  · have := hA e
    have : a * s ≤ ρ * s * s := mul_le_mul_of_nonneg_right haρs hs0.le
    rw [hden] at *
    linarith
  · have h1 : q / den * (ω / D) * Aw 𝒯 w x.1 e ≤ q / den * (ω / D) * den :=
      mul_le_mul_of_nonneg_left (hA e) (by have := hC.hω; positivity)
    have h2 : q / den * (ω / D) * den = q * ω / D := by field_simp
    have h3 : q * ω / D ≤ c * q / D := by
      rw [div_le_div_iff_of_pos_right hD0]; linarith [mul_le_mul_of_nonneg_left hC.hcω hq0.le]
    linarith
  · intro ev hev
    exact hl x.1 e (ks ev) (hos.supp ev hev).2

theorem stepWG (hS : Sys 𝒯 w N D) (hP : Par D q a T) (x : St α T)
    (hG : GoodS 𝒯 w N D q a T x) (hT : ck x < T) (v : ι) :
    ∑ ev, pS 𝒯 w q a T x ev * (ZW N D q a T v (nx T x ev) - ZW N D q a T v x) ≤ 0 ∧
    ∑ ev, pS 𝒯 w q a T x ev * (ZW N D q a T v (nx T x ev) - ZW N D q a T v x) ^ 2
      ≤ 11 * q * a / D ∧
    ∀ ev, pS 𝒯 w q a T x ev ≠ 0 → ZW N D q a T v (nx T x ev) - ZW N D q a T v x ≤ 1 / D := by
  obtain ⟨hos, -, -, hd⟩ := good_step hS hP x hG hT
  obtain ⟨-, hs1, has, hmas, -, ha1, -⟩ := par_at hS.hm hP hT.le
  have hD7 : 7 ≤ D := by
    have h1 : D * a * sq q (ck x) ≤ D := by
      have hD0 : 0 ≤ D := by linarith [hS.hm]
      have : a * sq q (ck x) ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hs1 hP.ha0.le]
      linarith [mul_le_mul_of_nonneg_left this hD0]
    linarith
  exact W_stepG hS hos v x.2.1 (ck x : ℝ) a hP.hq hD7 hP.ha0 ha1 (hd v) _
    (fun ev => by simp only [ZW, ck_nx hT]; push_cast; rfl)

end Chain

/-! ## The Freedman tails of the three families -/

section Tails
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {D q a : ℝ} {T : ℕ}

/-- The tracked quantities: compensated edge weights (two signs), live degrees, discard
degrees. -/
noncomputable def ZfG (𝒯 : Finset (Finset α)) (w : Finset α → ℝ) (N : ι → Finset α)
    (D q a c : ℝ) (T : ℕ) : Kind α ι → St α T → ℝ
  | Sum.inl (e, b) => ZG 𝒯 w D q c T e b
  | Sum.inr (Sum.inl v) => ZY N D q T v
  | Sum.inr (Sum.inr v) => ZW N D q a T v

/-- The Bernstein parameters at horizon `j`. -/
noncomputable def θG (D q a Λ δ b0 V0 : ℝ) : Kind α ι → ℕ → ℝ
  | Sum.inl _, j => (1 - δ) * a * D * sq q j / (bk b0 * V0)
  | Sum.inr (Sum.inl _), j => D * sq q j / (240 * Λ)
  | Sum.inr (Sum.inr _), _ => D / (44 * Λ)

/-- The thresholds at horizon `j`. -/
noncomputable def cG (D q a c : ℝ) : Kind α ι → ℕ → ℝ
  | Sum.inl _, j => a / sq q j - c / (D * sq q j ^ 2)
  | Sum.inr (Sum.inl _), _ => 5
  | Sum.inr (Sum.inr _), _ => a / 2

/-- The increment bounds `θ ΔZ ≤ b`. -/
noncomputable def bG (Λ b0 : ℝ) : Kind α ι → ℝ
  | Sum.inl _ => b0
  | Sum.inr (Sum.inl _) => 1 / (40 * Λ)
  | Sum.inr (Sum.inr _) => 1 / (44 * Λ)

/-- The variance bounds at step `k` for horizon `j`. -/
noncomputable def vG (D q a V0 : ℝ) : Kind α ι → ℕ → ℕ → ℝ
  | Sum.inl _, _, k => V0 * q / (D * sq q k ^ 2)
  | Sum.inr (Sum.inl _), j, _ => 120 * q / (D * sq q j)
  | Sum.inr (Sum.inr _), _, _ => 11 * q * a / D

/-- The exponents: `XE = (1-δ)² a² D / (2 bk(b0) V0)`, `XY = D s_T / (480 Λ)`,
`XW = a D / (176 Λ)`. -/
noncomputable def XG (D q a Λ δ b0 V0 : ℝ) (T : ℕ) : Kind α ι → ℝ
  | Sum.inl _ => (1 - δ) ^ 2 * a ^ 2 * D / (2 * bk b0 * V0)
  | Sum.inr (Sum.inl _) => D * sq q T / (480 * Λ)
  | Sum.inr (Sum.inr _) => a * D / (176 * Λ)

theorem V0_pos {ω ℓ ρ c V0 M0 b0 δ : ℝ} (hD : 0 < D) (hq : 0 < q) (hq1 : q < 1)
    (hC : EConst D q a T ω ℓ ρ c V0 M0 b0 δ) : 0 < V0 := by
  have h1 : 0 < 2 * q * D := by positivity
  have hc : 0 < c := lt_of_lt_of_le h1 hC.hcq
  have h2 : 0 < 2 * ℓ * (1 + ρ) + 16 * q * D + 32 * q * c + 4 * q * c ^ 2 := by
    have := hC.hℓ; have := hC.hρ0; positivity
  have h3 := hC.hV
  have h4 : 0 < (1 - q) ^ 4 := by have : 0 < 1 - q := by linarith
                                  positivity
  by_contra h
  push Not at h
  linarith [mul_le_mul_of_nonneg_left h h4.le]

theorem step_allG (hS : Sys 𝒯 w N D) (hP : Par D q a T) {ω ℓ ρ c V0 M0 b0 δ : ℝ}
    (hW : WMax 𝒯 w D ω) (hl : Loss 𝒯 w D ℓ) (hC : EConst D q a T ω ℓ ρ c V0 M0 b0 δ)
    (Λ : ℝ) (hΛ1 : 1 ≤ Λ)
    (x : St α T) (hG : GoodS 𝒯 w N D q a T x) (hT : ck x < T) (k : Kind α ι) (j : ℕ)
    (hij : ck x < j) (hjT : j ≤ T) :
    ∑ ev, pS 𝒯 w q a T x ev * (ZfG 𝒯 w N D q a c T k (nx T x ev) - ZfG 𝒯 w N D q a c T k x)
      ≤ 0 ∧
    ∑ ev, pS 𝒯 w q a T x ev * (ZfG 𝒯 w N D q a c T k (nx T x ev) - ZfG 𝒯 w N D q a c T k x) ^ 2
      ≤ vG D q a V0 k j (ck x) ∧
    ∀ ev, pS 𝒯 w q a T x ev ≠ 0 →
      θG D q a Λ δ b0 V0 k j * (ZfG 𝒯 w N D q a c T k (nx T x ev) - ZfG 𝒯 w N D q a c T k x)
        ≤ bG Λ b0 k := by
  have hm := hS.hm
  have hD0 : 0 < D := by linarith
  obtain ⟨hq0, hq16, -⟩ := par_q hm hP
  obtain ⟨hsi0, -, -, -, -, -, -⟩ := par_at hm hP hT.le
  obtain ⟨hsj0, hsj1, hasj, -, -, -, hsTj⟩ := par_at hm hP hjT
  have hji : sq q j ≤ sq q (ck x) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hij.le
  have hΛ0 : 0 < Λ := by linarith
  rcases k with ⟨e, b⟩ | v | v
  · obtain ⟨h1, h2, h3⟩ := stepEG hS hP hW hl hC x hG hT e b
    have hV0 := V0_pos hD0 hq0 (by linarith) hC
    have hbk : 0 < bk b0 := lt_of_lt_of_le (by norm_num) (bk_half hC.hb0)
    have hθ0 : 0 ≤ (1 - δ) * a * D * sq q j / (bk b0 * V0) := by
      have := hC.hδ1; have := hP.ha0
      apply div_nonneg _ (by positivity)
      have : 0 ≤ 1 - δ := by linarith
      positivity
    refine ⟨h1, h2, fun ev hev => ?_⟩
    show (1 - δ) * a * D * sq q j / (bk b0 * V0) * _ ≤ b0
    have hM : |ZG 𝒯 w D q c T e b (nx T x ev) - ZG 𝒯 w D q c T e b x|
        ≤ M0 / (D * sq q j ^ 2) := by
      refine (h3 ev hev).trans ?_
      have hM0 : 0 ≤ M0 := by
        have h := hC.hM
        have : 0 ≤ ℓ + 4 * q * D + 2 * q * c := by
          have := hC.hℓ; have : 0 ≤ c := le_trans (by positivity) hC.hcq; positivity
        have h1q : 0 < (1 - q) ^ 2 := by have : 0 < 1 - q := by linarith
                                         positivity
        by_contra hh; push Not at hh; linarith [mul_lt_mul_of_pos_left hh h1q]
      apply div_le_div_of_nonneg_left hM0 (by positivity)
      have : sq q j ^ 2 ≤ sq q (ck x) ^ 2 := pow_le_pow_left₀ hsj0.le hji 2
      linarith [mul_le_mul_of_nonneg_left this hD0.le]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg hθ0]
    refine (mul_le_mul_of_nonneg_left hM hθ0).trans ?_
    have e1 : (1 - δ) * a * D * sq q j / (bk b0 * V0) * (M0 / (D * sq q j ^ 2))
        = (1 - δ) * M0 * (a / sq q j) / (bk b0 * V0) := by
      field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have haρ : a / sq q j ≤ ρ := by
      rw [div_le_iff₀ hsj0]
      exact hC.haρ.trans (mul_le_mul_of_nonneg_left hsTj hC.hρ0)
    have h1δ : 0 ≤ 1 - δ := by linarith [hC.hδ1]
    have hM0' : 0 ≤ M0 := by
      have h := hC.hM
      have : 0 ≤ ℓ + 4 * q * D + 2 * q * c := by
        have := hC.hℓ; have : 0 ≤ c := le_trans (by positivity) hC.hcq; positivity
      have h1q : 0 < (1 - q) ^ 2 := by have : 0 < 1 - q := by linarith
                                       positivity
      by_contra hh; push Not at hh; linarith [mul_lt_mul_of_pos_left hh h1q]
    have hM0 : 0 ≤ (1 - δ) * M0 := mul_nonneg h1δ hM0'
    have := mul_le_mul_of_nonneg_left haρ hM0
    linarith [hC.hbM]
  · obtain ⟨h1, h2, h3⟩ := stepY hS hP x hG hT v
    refine ⟨h1, h2.trans ?_, fun ev hev => ?_⟩
    · show 120 * q / (D * sq q (ck x)) ≤ 120 * q / (D * sq q j)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hji hD0.le]
    · show D * sq q j / (240 * Λ) * _ ≤ 1 / (40 * Λ)
      have hθ0 : 0 ≤ D * sq q j / (240 * Λ) := by positivity
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg hθ0]
      have h4 : 6 / (D * sq q (ck x)) ≤ 6 / (D * sq q j) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [mul_le_mul_of_nonneg_left hji hD0.le])
      refine (mul_le_mul_of_nonneg_left ((h3 ev hev).trans h4) hθ0).trans (le_of_eq ?_)
      field_simp; ring
  · obtain ⟨h1, h2, h3⟩ := stepWG hS hP x hG hT v
    refine ⟨h1, h2, fun ev hev => ?_⟩
    show D / (44 * Λ) * _ ≤ 1 / (44 * Λ)
    have hθ0 : 0 ≤ D / (44 * Λ) := by positivity
    refine (mul_le_mul_of_nonneg_left (h3 ev hev) hθ0).trans (le_of_eq ?_)
    field_simp

theorem tail_allG (hS : Sys 𝒯 w N D) (hP : Par D q a T) {ω ℓ ρ c V0 M0 b0 δ : ℝ}
    (hC : EConst D q a T ω ℓ ρ c V0 M0 b0 δ) (Λ : ℝ) (hΛ1 : 1 ≤ Λ) (hΛ : T * q ≤ Λ)
    (k : Kind α ι) (j : ℕ) (hjT : j ≤ T) :
    -θG D q a Λ δ b0 V0 k j * (cG D q a c k j - ZfG 𝒯 w N D q a c T k (x0 α T))
      + bk (bG Λ b0 k) * θG D q a Λ δ b0 V0 k j ^ 2
        * ∑ i ∈ Finset.Ico (ck (x0 α T)) j, vG D q a V0 k j i
      ≤ -XG D q a Λ δ b0 V0 T k ∧
    0 ≤ θG D q a Λ δ b0 V0 k j ∧ (∀ i, 0 ≤ vG D q a V0 k j i) ∧
    0 ≤ bG Λ b0 k ∧ bG Λ b0 k ≤ 1 := by
  have hm := hS.hm
  have hD0 : 0 < D := by linarith
  obtain ⟨hq0, hq16, -⟩ := par_q hm hP
  obtain ⟨hsj0, hsj1, hasj, -, hms, ha1, hsTj⟩ := par_at hm hP hjT
  have hΛ0 : 0 < Λ := by linarith
  have hs00 : sq q 0 = 1 := by simp [T9Eq.sq]
  have hck0 : ck (x0 α T) = 0 := rfl
  rw [hck0, ← Finset.range_eq_Ico]
  have hjq : (j : ℝ) * q ≤ Λ := by
    have : (j : ℝ) ≤ T := by exact_mod_cast hjT
    linarith [mul_le_mul_of_nonneg_right this hq0.le]
  have hbkΛ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → bk t ≤ 1 := fun t _ ht => bk_le_one ht
  set s := sq q j with hs
  rcases k with ⟨e, b⟩ | v | v
  · have hV0 := V0_pos hD0 hq0 (by linarith) hC
    have hbk : 0 < bk b0 := lt_of_lt_of_le (by norm_num) (bk_half hC.hb0)
    have h1δ : 0 ≤ 1 - δ := by linarith [hC.hδ1]
    have hz : ZfG 𝒯 w N D q a c T (Sum.inl (e, b)) (x0 α T) = -(c / D) := by
      show sgn b * (Aw 𝒯 w Finset.univ e / sq q 0 ^ 2 - 1) - c / (D * sq q 0 ^ 2) = _
      rw [Aw_univ hS, hs00]; simp
    rw [hz]
    refine ⟨?_, ?_, fun i => ?_, hC.hb0, hC.hb1⟩
    · show -((1 - δ) * a * D * s / (bk b0 * V0)) * ((a / s - c / (D * s ^ 2)) - -(c / D))
          + bk b0 * ((1 - δ) * a * D * s / (bk b0 * V0)) ^ 2
            * ∑ i ∈ Finset.range j, V0 * q / (D * sq q i ^ 2)
        ≤ -((1 - δ) ^ 2 * a ^ 2 * D / (2 * bk b0 * V0))
      set θ := (1 - δ) * a * D * s / (bk b0 * V0) with hθ
      have hθ0 : 0 ≤ θ := by have := hP.ha0; rw [hθ]; positivity
      have hsum : ∑ i ∈ Finset.range j, V0 * q / (D * sq q i ^ 2) ≤ V0 / (2 * D * s ^ 2) := by
        have e1 : ∑ i ∈ Finset.range j, V0 * q / (D * sq q i ^ 2)
            = (V0 / D) * ∑ i ∈ Finset.range j, q / sq q i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
        rw [e1]
        have := geom_sum q hq0.le (by linarith) j
        calc V0 / D * ∑ i ∈ Finset.range j, q / sq q i ^ 2 ≤ V0 / D * (1 / (2 * s ^ 2)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = V0 / (2 * D * s ^ 2) := by field_simp
      have hgap : (1 - δ) * (a / s) ≤ (a / s - c / (D * s ^ 2)) - -(c / D) := by
        have h1 : c / (D * s ^ 2) ≤ δ * (a / s) := by
          rw [div_le_iff₀ (by positivity)]
          have h2 := hC.hδ
          have h3 : δ * (a * sq q T * D) ≤ δ * (a * s * D) := by
            apply mul_le_mul_of_nonneg_left _ hC.hδ0
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsTj hP.ha0.le) hD0.le
          have e : δ * (a / s) * (D * s ^ 2) = δ * (a * s * D) := by field_simp
          linarith
        have h4 : 0 ≤ c / D := by
          have : 0 ≤ c := le_trans (by positivity) hC.hcq
          positivity
        linarith
      have h1 : -θ * ((a / s - c / (D * s ^ 2)) - -(c / D)) ≤ -θ * ((1 - δ) * (a / s)) := by
        linarith [mul_le_mul_of_nonneg_left hgap hθ0]
      have h2 : bk b0 * θ ^ 2 * ∑ i ∈ Finset.range j, V0 * q / (D * sq q i ^ 2)
          ≤ bk b0 * θ ^ 2 * (V0 / (2 * D * s ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      have e3 : -θ * ((1 - δ) * (a / s)) + bk b0 * θ ^ 2 * (V0 / (2 * D * s ^ 2))
          = -((1 - δ) ^ 2 * a ^ 2 * D / (2 * bk b0 * V0)) := by
        rw [hθ]; field_simp; ring
      linarith
    · show 0 ≤ (1 - δ) * a * D * s / (bk b0 * V0)
      have := hP.ha0; positivity
    · show 0 ≤ V0 * q / (D * sq q i ^ 2)
      have : 0 < sq q i := pow_pos (by linarith) i
      positivity
  · have hz : ZfG 𝒯 w N D q a c T (Sum.inr (Sum.inl v)) (x0 α T) ≤ 4 := by
      show ((N v ∩ Finset.univ).card : ℝ) / (D * sq q 0) ≤ 4
      rw [hs00, mul_one, Finset.inter_univ, div_le_iff₀ hD0]
      exact hS.nvm v
    have hb : 0 ≤ 1 / (40 * Λ) ∧ 1 / (40 * Λ) ≤ 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]; linarith
    refine ⟨?_, ?_, fun i => ?_, hb.1, hb.2⟩
    · show -(D * s / (240 * Λ)) * (5 - ZfG 𝒯 w N D q a c T (Sum.inr (Sum.inl v)) (x0 α T))
          + bk (1 / (40 * Λ)) * (D * s / (240 * Λ)) ^ 2
            * ∑ i ∈ Finset.range j, 120 * q / (D * s)
        ≤ -(D * sq q T / (480 * Λ))
      set θ := D * s / (240 * Λ) with hθ
      have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hbk := hbkΛ _ hb.1 hb.2
      have hbk0 : 0 ≤ bk (1 / (40 * Λ)) := bk_nonneg hb.1
      have h1 : (j : ℝ) * (120 * q / (D * s)) ≤ 120 * Λ / (D * s) := by
        rw [show (j : ℝ) * (120 * q / (D * s)) = 120 * ((j : ℝ) * q) / (D * s) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : bk (1 / (40 * Λ)) * θ ^ 2 * ((j : ℝ) * (120 * q / (D * s)))
          ≤ 1 * θ ^ 2 * (120 * Λ / (D * s)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hbk (sq_nonneg _)) h1 (by positivity)
          (by positivity)
      have e3 : 1 * θ ^ 2 * (120 * Λ / (D * s)) = θ / 2 := by rw [hθ]; field_simp; ring
      have e4 : D * sq q T / (480 * Λ) ≤ θ / 2 := by
        rw [hθ, show D * s / (240 * Λ) / 2 = D * s / (480 * Λ) by field_simp; ring]
        exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hsTj hD0.le]) (by positivity)
      have h5 : -θ * (5 - ZfG 𝒯 w N D q a c T (Sum.inr (Sum.inl v)) (x0 α T)) ≤ -θ := by
        linarith [mul_le_mul_of_nonneg_left hz hθ0]
      linarith
    · show 0 ≤ D * s / (240 * Λ); positivity
    · show 0 ≤ 120 * q / (D * s); positivity
  · have hz : ZfG 𝒯 w N D q a c T (Sum.inr (Sum.inr v)) (x0 α T) = 0 := by
      show ((N v ∩ ∅).card : ℝ) / D - 10 * q * a * ((0 : ℕ) : ℝ) = 0
      simp
    have hb : 0 ≤ 1 / (44 * Λ) ∧ 1 / (44 * Λ) ≤ 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]; linarith
    rw [hz]
    refine ⟨?_, ?_, fun i => ?_, hb.1, hb.2⟩
    · show -(D / (44 * Λ)) * (a / 2 - 0)
          + bk (1 / (44 * Λ)) * (D / (44 * Λ)) ^ 2 * ∑ i ∈ Finset.range j, 11 * q * a / D
        ≤ -(a * D / (176 * Λ))
      set θ := D / (44 * Λ) with hθ
      have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hbk := hbkΛ _ hb.1 hb.2
      have hbk0 : 0 ≤ bk (1 / (44 * Λ)) := bk_nonneg hb.1
      have ha0 := hP.ha0
      have h1 : (j : ℝ) * (11 * q * a / D) ≤ 11 * a * Λ / D := by
        rw [show (j : ℝ) * (11 * q * a / D) = 11 * a * ((j : ℝ) * q) / D by ring]
        exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hjq ha0.le]) (by positivity)
      have h2 : bk (1 / (44 * Λ)) * θ ^ 2 * ((j : ℝ) * (11 * q * a / D))
          ≤ 1 * θ ^ 2 * (11 * a * Λ / D) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hbk (sq_nonneg _)) h1 (by positivity)
          (by positivity)
      have e3 : 1 * θ ^ 2 * (11 * a * Λ / D) = θ * a / 4 := by rw [hθ]; field_simp; ring
      have e4 : θ * a / 4 = a * D / (176 * Λ) := by rw [hθ]; field_simp; ring
      have e5 : -θ * (a / 2 - 0) = -(θ * a / 2) := by ring
      linarith
    · show 0 ≤ D / (44 * Λ); positivity
    · show 0 ≤ 11 * q * a / D; have := hP.ha0; positivity

end Tails

/-! ## The failure probability and the packing -/

section Assemble
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {D q a : ℝ} {T : ℕ}

/-- The total failure weight: edges (two signs) at `XE`, live and discard degrees at `XY`,
`XW`, over the `T + 1` horizons. -/
noncomputable def failG (α ι : Type*) [Fintype α] [Fintype ι] (D q a Λ δ b0 V0 : ℝ) (T : ℕ) :
    ℝ :=
  ((T : ℝ) + 1) * (2 * (Fintype.card α : ℝ) * Real.exp (-((1 - δ) ^ 2 * a ^ 2 * D
      / (2 * bk b0 * V0)))
    + (Fintype.card ι : ℝ) * Real.exp (-(D * sq q T / (480 * Λ)))
    + (Fintype.card ι : ℝ) * Real.exp (-(a * D / (176 * Λ))))

set_option maxHeartbeats 1000000 in
/-- **Freedman bound for the equalized process**: the probability that some edge weight leaves
its band, or some degree its bound, by time `T` is at most `failG`. -/
theorem pr_bad_G (hS : Sys 𝒯 w N D) (hP : Par D q a T) {ω ℓ ρ c V0 M0 b0 δ : ℝ}
    (hW : WMax 𝒯 w D ω) (hl : Loss 𝒯 w D ℓ) (hC : EConst D q a T ω ℓ ρ c V0 M0 b0 δ)
    (Λ : ℝ) (hΛ1 : 1 ≤ Λ) (hΛ : T * q ≤ Λ) :
    Pr (KK 𝒯 w N D q a T) T (x0 α T) (fun y => ¬ GoodS 𝒯 w N D q a T y) ≤
      failG α ι D q a Λ δ b0 V0 T := by
  classical
  have hK := KK_isKernel hS hP
  have hm := hS.hm
  have hm0 : 0 < D := by linarith
  have hjT : ∀ j : Fin (T + 1), j.val ≤ T := fun j => Nat.lt_succ_iff.mp j.isLt
  refine le_trans (stopped_freedman hK (fun _ => True) (GoodS 𝒯 w N D q a T) ck T
    (Finset.univ : Finset (Kind α ι × Fin (T + 1))) (fun k => k.2.val)
    (fun k => ZfG 𝒯 w N D q a c T k.1) (fun k => θG D q a Λ δ b0 V0 k.1 k.2.val)
    (fun k => cG D q a c k.1 k.2.val) (fun k => bG Λ b0 k.1)
    (fun k i => vG D q a V0 k.1 k.2.val i)
    (fun _ _ _ _ => trivial) ?hsize ?hθ ?hv ?hb0 ?hb1 ?hmean ?hvar ?hb ?hbad
    (fun y => ¬ GoodS 𝒯 w N D q a T y) T le_rfl (fun y _ h => Or.inl h) T (x0 α T) trivial
    (by show 0 + T = T; simp)) ?_
  case hsize =>
    intro x y _ hG hT hpos
    obtain ⟨ev, -, rfl⟩ := KK_pos hG hT y hpos
    exact ck_nx hT ev
  case hθ =>
    rintro ⟨k, j⟩ _
    exact (tail_allG hS hP hC Λ hΛ1 hΛ k j.val (hjT j)).2.1
  case hv =>
    rintro ⟨k, j⟩ _ i
    exact (tail_allG hS hP hC Λ hΛ1 hΛ k j.val (hjT j)).2.2.1 i
  case hb0 =>
    rintro ⟨k, j⟩ _
    exact (tail_allG hS hP hC Λ hΛ1 hΛ k j.val (hjT j)).2.2.2.1
  case hb1 =>
    rintro ⟨k, j⟩ _
    exact (tail_allG hS hP hC Λ hΛ1 hΛ k j.val (hjT j)).2.2.2.2
  case hmean =>
    rintro ⟨k, j⟩ _ x _ hG hT hj
    exact (KK_sum hG hT _).trans_le
      (step_allG hS hP hW hl hC Λ hΛ1 x hG hT k j.val hj (hjT j)).1
  case hvar =>
    rintro ⟨k, j⟩ _ x _ hG hT hj
    exact (KK_sum hG hT _).trans_le
      (step_allG hS hP hW hl hC Λ hΛ1 x hG hT k j.val hj (hjT j)).2.1
  case hb =>
    rintro ⟨k, j⟩ _ x y _ hG hT hj hpos
    obtain ⟨ev, hev, rfl⟩ := KK_pos hG hT y hpos
    exact (step_allG hS hP hW hl hC Λ hΛ1 x hG hT k j.val hj (hjT j)).2.2 ev hev
  case hbad =>
    intro y _ hy _
    obtain ⟨hs0, -, -, -, -, -, -⟩ := par_at hm hP (hjT y.2.2.2)
    have hs0' : 0 < sq q (ck y) := hs0
    unfold T9Eq.GoodS at hy
    simp only [not_and_or, not_forall, not_le] at hy
    rcases hy with ⟨e, he⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
    · rw [lt_abs] at he
      have e1 : a / sq q (ck y) = (a * sq q (ck y)) / sq q (ck y) ^ 2 := by field_simp
      rcases he with h | h
      · refine ⟨(Sum.inl (e, true), y.2.2.2), Finset.mem_univ _, rfl, ?_⟩
        show a / sq q (ck y) - c / (D * sq q (ck y) ^ 2)
          ≤ sgn true * (Aw 𝒯 w y.1 e / sq q (ck y) ^ 2 - 1) - c / (D * sq q (ck y) ^ 2)
        have e2 : sgn true * (Aw 𝒯 w y.1 e / sq q (ck y) ^ 2 - 1)
            = (Aw 𝒯 w y.1 e - sq q (ck y) ^ 2) / sq q (ck y) ^ 2 := by
          simp only [sgn]; field_simp; simp
        rw [e1, e2]
        have := (div_le_div_iff_of_pos_right (pow_pos hs0' 2)).mpr h.le
        linarith
      · refine ⟨(Sum.inl (e, false), y.2.2.2), Finset.mem_univ _, rfl, ?_⟩
        show a / sq q (ck y) - c / (D * sq q (ck y) ^ 2)
          ≤ sgn false * (Aw 𝒯 w y.1 e / sq q (ck y) ^ 2 - 1) - c / (D * sq q (ck y) ^ 2)
        have e2 : sgn false * (Aw 𝒯 w y.1 e / sq q (ck y) ^ 2 - 1)
            = (-(Aw 𝒯 w y.1 e - sq q (ck y) ^ 2)) / sq q (ck y) ^ 2 := by
          simp only [sgn]; field_simp; simp
        rw [e1, e2]
        have := (div_le_div_iff_of_pos_right (pow_pos hs0' 2)).mpr h.le
        linarith
    · refine ⟨(Sum.inr (Sum.inl v), y.2.2.2), Finset.mem_univ _, rfl, ?_⟩
      show (5 : ℝ) ≤ ((N v ∩ y.1).card : ℝ) / (D * sq q (ck y))
      rw [le_div_iff₀ (by positivity)]
      linarith
    · refine ⟨(Sum.inr (Sum.inr v), y.2.2.2), Finset.mem_univ _, rfl, ?_⟩
      show a / 2 ≤ ((N v ∩ y.2.1).card : ℝ) / D - 10 * q * a * (ck y : ℝ)
      have : 10 * q * a * (ck y : ℝ) + a / 2 < ((N v ∩ y.2.1).card : ℝ) / D := by
        rw [lt_div_iff₀ hm0]; linarith
      linarith
  calc ∑ k : Kind α ι × Fin (T + 1), Real.exp (-θG D q a Λ δ b0 V0 k.1 k.2.val
          * (cG D q a c k.1 k.2.val - ZfG 𝒯 w N D q a c T k.1 (x0 α T))
          + bk (bG Λ b0 k.1) * θG D q a Λ δ b0 V0 k.1 k.2.val ^ 2
            * ∑ i ∈ Finset.Ico (ck (x0 α T)) k.2.val, vG D q a V0 k.1 k.2.val i)
      ≤ ∑ k : Kind α ι × Fin (T + 1), Real.exp (-XG D q a Λ δ b0 V0 T k.1) :=
        Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr
          (tail_allG hS hP hC Λ hΛ1 hΛ k.1 k.2.val (hjT k.2)).1
    _ = failG α ι D q a Λ δ b0 V0 T := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [XG, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_bool]
        unfold failG
        push_cast
        ring

end Assemble

end OverfullExplicit.Palette.T9G
