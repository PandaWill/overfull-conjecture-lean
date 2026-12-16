import OverfullExplicit.Palette.T10HWedge
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# T10HInst: the preliminary packing with explicit constants (H2 + H3 instance)

The chain H1–H8 with `q = 1/(16 D²)`, `T q ≤ p ≤ (T+1) q`, `W = 2/D`, `Δ = 4 p D`,
`q' = q (1 - 16 p)`.  Thresholds (all exact):

| quantity | items | `h` | compensator `c` | threshold | `θ` | exponent `≥` |
|---|---|---|---|---|---|---|
| degree (stop R1) | `diag (N v)`, `|N v| ≤ 25D/8` | 2 | `q · 25D/8` | `4pD` | `7/100` | `.0304 pD` |
| window | `diag (M j)`, `|M j| ≤ D` | 2 | `q D` | `201/200 · pD` | `1/800` | `3.12·10⁻⁶ pD` |
| size | `diag univ` | 3 | `q |α|` | `p|α| + pD²/100` | `1/5600` | `8.9·10⁻⁷ pD²` |
| dead wedges (stop R2) | `S k`, `|S k| ≤ D` | 2 | `2 q D` | `21/10 · pD` | `1/80` | `6.2·10⁻⁴ pD` |
| wedge product | `S k` | 2 | — | deviation `ε p² D` | `ε/4.21` | `ε² p² D / 8.5` |

The wedge variance over the run is `T vW ≤ 4.2 p²D + 4p³D + 5.32 p ≤ 4.21 p²D` (second hits
`2 · 2.1pD · q` per tick dominate; the cruder bound 20p²D is not needed, and 8p²D
would be the value for the stop at 4pD).  Failure: counters `≤ 25/1024`, wedges `≤ 1/4`.
-/

namespace OverfullExplicit.Palette.T10H

open Finset OverfullExplicit.Palette.T9 OverfullExplicit.Palette.T9Eq
  OverfullExplicit.Palette.Freedman

/-- Exponent of a counter from a lower bound on `Δc - c T` and an upper bound on the variance. -/
theorem Xc_ge (T h : ℕ) (c Δc θ lo V : ℝ) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hθ1 : θ * h ≤ 1)
    (hlo : lo ≤ Δc - c * T) (hV : (T : ℝ) * (h * c + c ^ 2) ≤ V) :
    θ * lo - θ ^ 2 * V ≤ Xc T h c Δc θ := by
  unfold Xc
  have hbk := bk_le_one hθ1
  have hbk0 := bk_nonneg (mul_nonneg hθ (Nat.cast_nonneg h))
  have hX : 0 ≤ (T : ℝ) * (h * c + c ^ 2) := by positivity
  have e1 : bk (θ * h) * θ ^ 2 * (T * (h * c + c ^ 2)) ≤ θ ^ 2 * V := by
    have := mul_le_mul hbk hV hX zero_le_one
    have h2 := sq_nonneg θ
    linarith [mul_le_mul_of_nonneg_left this h2]
  have e2 := mul_le_mul_of_nonneg_left hlo hθ
  linarith

/-- `T (h m q + (m q)²) ≤ p m (h + cmax)` when `T q ≤ p`, `m q ≤ cmax`. -/
theorem V_le (T h : ℕ) (q m p cmax : ℝ) (hq : 0 ≤ q) (hm : 0 ≤ m) (hT : (T : ℝ) * q ≤ p)
    (hc : m * q ≤ cmax) : (T : ℝ) * (h * (m * q) + (m * q) ^ 2) ≤ p * m * (h + cmax) := by
  have e : (T : ℝ) * (h * (m * q) + (m * q) ^ 2) = (T * q) * m * (h + m * q) := by ring
  rw [e]
  have h1 : 0 ≤ (h : ℝ) + m * q := by positivity
  have h2 : (T : ℝ) * q * m ≤ p * m := mul_le_mul_of_nonneg_right hT hm
  have h3 : 0 ≤ p * m := le_trans (by positivity) h2
  calc (T : ℝ) * q * m * (h + m * q) ≤ p * m * (h + m * q) := mul_le_mul_of_nonneg_right h2 h1
    _ ≤ p * m * (h + cmax) := mul_le_mul_of_nonneg_left (by linarith) h3

set_option maxHeartbeats 2000000 in
/-- `U₀² - q'² T ≥ p² (1 - 34 p)` for `q' = q (1 - 16 p)`, `T q ≤ p ≤ (T+1) q`. -/
theorem U_low (p q : ℝ) (T : ℕ) (hp : 0 < p) (hp1 : p ≤ 1 / 1000) (hq0 : 0 < q)
    (h2q : 2 * q ≤ p) (h3q : 3 * q ≤ p ^ 2) (hT1 : (T : ℝ) * q ≤ p) (hT2 : p ≤ ((T : ℝ) + 1) * q) :
    p ^ 2 * (1 - 34 * p) ≤ U (q * (1 - 16 * p)) T 0 ^ 2 - (q * (1 - 16 * p)) ^ 2 * T := by
  set q' := q * (1 - 16 * p) with hq'd
  have h16 : 0 ≤ 1 - 16 * p := by linarith
  have hq'0 : 0 ≤ q' := mul_nonneg hq0.le h16
  have hq'q : q' ≤ q := by linarith [mul_pos hp hq0]
  have hq1 : q ≤ 1 := by linarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  set x := q' * T with hxd
  have hqT : p - q ≤ q * T := by linarith
  have hx : x = (1 - 16 * p) * (q * T) := by rw [hxd, hq'd]; ring
  have hxle : x ≤ p := by
    rw [hx]
    have : 0 ≤ q * T := mul_nonneg hq0.le hT0
    linarith [mul_nonneg hp.le this]
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg h16 (mul_nonneg hq0.le hT0)
  have hxge : (1 - 16 * p) * (p - q) ≤ x := by rw [hx]; exact mul_le_mul_of_nonneg_left hqT h16
  have hU := U_zero_ge (T := T) hq'0 (hq'q.trans hq1)
  rw [← hxd] at hU
  have hy0 : 0 ≤ x - x ^ 2 / 2 := by linarith [mul_le_mul_of_nonneg_left (hxle.trans hp1) hx0]
  have hU2 : (x - x ^ 2 / 2) ^ 2 ≤ U q' T 0 ^ 2 := pow_le_pow_left₀ hy0 hU 2
  have hA : x ^ 2 * (1 - x) ≤ (x - x ^ 2 / 2) ^ 2 := by linarith [sq_nonneg (x ^ 2)]
  have hB0 : 0 ≤ (1 - 16 * p) * (p - q) := mul_nonneg h16 (by linarith)
  have hB : ((1 - 16 * p) * (p - q)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hB0 hxge 2
  have hC : (1 - 32 * p) * (p ^ 2 - 2 * p * q) ≤ ((1 - 16 * p) * (p - q)) ^ 2 := by
    have e : ((1 - 16 * p) * (p - q)) ^ 2 = (1 - 16 * p) ^ 2 * (p - q) ^ 2 := by ring
    rw [e]
    have h1 : 1 - 32 * p ≤ (1 - 16 * p) ^ 2 := by linarith [sq_nonneg p]
    have h2 : p ^ 2 - 2 * p * q ≤ (p - q) ^ 2 := by linarith [sq_nonneg q]
    have h3 : 0 ≤ p ^ 2 - 2 * p * q := by linarith [mul_le_mul_of_nonneg_left h2q hp.le]
    exact mul_le_mul h1 h2 h3 (sq_nonneg _)
  have h1x : 1 - p ≤ 1 - x := by linarith
  have hE : (1 - 32 * p) * (p ^ 2 - 2 * p * q) * (1 - p) ≤ x ^ 2 * (1 - x) :=
    mul_le_mul (hC.trans hB) h1x (by linarith) (sq_nonneg _)
  have hq'2 : q' ^ 2 * T ≤ q * p := by
    have h1 : q' ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hq'0 hq'q 2
    have h2 := mul_le_mul_of_nonneg_right h1 hT0
    have h3 : q ^ 2 * T = q * (T * q) := by ring
    have h4 := mul_le_mul_of_nonneg_left hT1 hq0.le
    linarith
  have hpq : 0 ≤ p ^ 2 * q := by positivity
  have hp3q : p ^ 3 * q ≤ p ^ 2 * q := by
    have : p ^ 3 * q = p * (p ^ 2 * q) := by ring
    rw [this]; linarith [mul_le_mul_of_nonneg_right hp1 hpq]
  have hp4 : 0 ≤ p ^ 4 := by positivity
  have hF : p ^ 2 * (1 - 33 * p) - 2 * p * q ≤ (1 - 32 * p) * (p ^ 2 - 2 * p * q) * (1 - p) := by
    linarith
  have h3pq : 3 * p * q ≤ p ^ 3 := by
    have := mul_le_mul_of_nonneg_left h3q hp.le
    linarith
  linarith

section Inst
variable {α ι ω κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype ω] [Fintype κ]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α}

set_option maxHeartbeats 8000000 in
/-- **the packing reserve (H2 + H3 with explicit constants).**  For a linear system `PSys` with
`w ≤ 2/D` (T11 on `G⁺`), stars of size `≤ 25D/8` (B's `card V ≤ n`), `p ≤ 1/1000`,
`T q ≤ p ≤ (T+1) q` (`q = 1/(16D²)`) and the two size conditions
`10⁶ ln(32 D²) ≤ p D`, `8.5 ln(32 D²) ≤ ε² p² D`, there is an edge-disjoint packing `P ⊆ 𝒯`
(the reserve) with
* packed degree `≤ 4 p D` at every star;
* at most `1.005 p D` packed edges in every window `M j` (`|M j| ≤ D`, triangles meet it in `≤ 2`);
* at most `p |α| + p D²/100` packed edges;
* for every wedge family `S k` (`≤ D` pairs of distinct edges, each triangle meeting `≤ 2`
  pairs): at least `|S k| p² (1 - 34 p) - ε p² D` wedges with both edges packed. -/
theorem prelim_H (D p ε : ℝ) (T : ℕ) (hS : PSys 𝒯 w N (2 / D)) (hD : 64 ≤ D) (hp : 0 < p)
    (hp1 : p ≤ 1 / 1000) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hT1 : (T : ℝ) * (1 / (16 * D ^ 2)) ≤ p) (hT2 : p ≤ ((T : ℝ) + 1) * (1 / (16 * D ^ 2)))
    (hα : (Fintype.card α : ℝ) ≤ 8 * D ^ 2) (hι : (Fintype.card ι : ℝ) ≤ 4 * D)
    (hN : ∀ v, ((N v).card : ℝ) ≤ 25 / 8 * D)
    (M : ω → Finset α) (hM2 : ∀ j, ∀ f ∈ 𝒯, (f ∩ M j).card ≤ 2)
    (hM : ∀ j, ((M j).card : ℝ) ≤ D) (hω : (Fintype.card ω : ℝ) ≤ 16 * D ^ 2)
    (S : κ → Finset (α × α)) (hne : ∀ k, ∀ ab ∈ S k, ab.1 ≠ ab.2)
    (hHw : ∀ k, Hits 𝒯 (S k) 2) (hSD : ∀ k, ((S k).card : ℝ) ≤ D)
    (hκ : (Fintype.card κ : ℝ) ≤ 8 * D ^ 2)
    (hpD : 10 ^ 6 * Real.log (32 * D ^ 2) ≤ p * D)
    (hε2 : 17 / 2 * Real.log (32 * D ^ 2) ≤ ε ^ 2 * p ^ 2 * D) :
    ∃ P ⊆ 𝒯, (∀ f ∈ P, ∀ f' ∈ P, f ≠ f' → Disjoint f f') ∧
      (∀ v, (((N v).filter (fun g => g ∈ P.biUnion id)).card : ℝ) ≤ 4 * p * D) ∧
      (∀ j, (((M j).filter (fun g => g ∈ P.biUnion id)).card : ℝ) ≤ 201 / 200 * p * D) ∧
      (((P.biUnion id).card : ℝ) ≤ p * Fintype.card α + p * D ^ 2 / 100) ∧
      (∀ k, ((S k).card : ℝ) * p ^ 2 * (1 - 34 * p) - ε * p ^ 2 * D
        ≤ (((S k).filter (fun ab => ab.1 ∈ P.biUnion id ∧ ab.2 ∈ P.biUnion id)).card : ℝ)) := by
  classical
  set q : ℝ := 1 / (16 * D ^ 2) with hqd
  have hD0 : 0 < D := by linarith
  have hq0 : 0 < q := by rw [hqd]; positivity
  have hqD2 : q * D ^ 2 = 1 / 16 := by rw [hqd]; field_simp
  have hDq : D * q = 1 / (16 * D) := by rw [hqd]; field_simp
  have hDq' : D * q ≤ 1 / 1000 := by
    rw [hDq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq1 : q ≤ 1 := by linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : (1:ℝ) ≤ D) : (1:ℝ) ≤ D ^ 2) hq0.le]
  have hqα : q * Fintype.card α ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_left hα hq0.le]
  have hL : q * Fintype.card α ≤ 1 := by linarith
  have hT1' : (T : ℝ) * q ≤ p := hT1
  have hT2' : p ≤ ((T : ℝ) + 1) * q := hT2
  have hlog1 : 1 ≤ Real.log (32 * D ^ 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith [mul_le_mul hD hD (by norm_num) (by linarith)]
  have hpD1 : 990000 ≤ p * D := by linarith
  have hpD0 : 0 < p * D := by positivity
  have hpq : q ≤ p := by
    have : q * D ≤ p * D := by linarith
    exact le_of_mul_le_mul_right this hD0
  set q' := q * (1 - 16 * p) with hq'd
  have hq'0 : 0 ≤ q' := mul_nonneg hq0.le (by linarith)
  have hq'q : q' ≤ q := by linarith [mul_pos hp hq0]
  have hq'Δ : q' ≤ q * (1 - 2 * (4 * p * D) * (2 / D)) := by
    rw [show 2 * (4 * p * D) * (2 / D) = 16 * p by field_simp; ring]
  -- the counters
  let I : ι ⊕ (ω ⊕ (Unit ⊕ κ)) → Finset (α × α) :=
    Sum.elim (fun v => diag (N v)) (Sum.elim (fun j => diag (M j))
      (Sum.elim (fun _ => diag Finset.univ) S))
  let hh : ι ⊕ (ω ⊕ (Unit ⊕ κ)) → ℕ :=
    Sum.elim (fun _ => 2) (Sum.elim (fun _ => 2) (Sum.elim (fun _ => 3) (fun _ => 2)))
  let c : ι ⊕ (ω ⊕ (Unit ⊕ κ)) → ℝ :=
    Sum.elim (fun _ => (25 / 8 * D) * q) (Sum.elim (fun _ => D * q)
      (Sum.elim (fun _ => (Fintype.card α : ℝ) * q) (fun _ => (2 * D) * q)))
  let Δc : ι ⊕ (ω ⊕ (Unit ⊕ κ)) → ℝ :=
    Sum.elim (fun _ => 4 * p * D) (Sum.elim (fun _ => 201 / 200 * p * D)
      (Sum.elim (fun _ => p * Fintype.card α + p * D ^ 2 / 100) (fun _ => 21 / 10 * p * D)))
  let θ : ι ⊕ (ω ⊕ (Unit ⊕ κ)) → ℝ :=
    Sum.elim (fun _ => 7 / 100) (Sum.elim (fun _ => 1 / 800)
      (Sum.elim (fun _ => 1 / 5600) (fun _ => 1 / 80)))
  have hH : ∀ r, Hits 𝒯 (I r) (hh r) := by
    rintro (v | j | u | k)
    · exact hits_star hS v
    · exact hits_diag 𝒯 (M j) 2 (hM2 j)
    · exact hits_univ hS
    · exact hHw k
  have hwtS : ∀ k, ∑ ab ∈ S k, wt ab = 2 * (S k).card := by
    intro k
    rw [Finset.sum_congr rfl fun ab hab => (show wt ab = 2 by unfold wt; rw [if_neg (hne k ab hab)]),
      Finset.sum_const, nsmul_eq_mul]; ring
  have hc : ∀ r, q * ∑ ab ∈ I r, wt ab ≤ c r := by
    rintro (v | j | u | k)
    · show q * ∑ ab ∈ diag (N v), wt ab ≤ (25 / 8 * D) * q
      rw [sum_wt_diag]; linarith [mul_le_mul_of_nonneg_left (hN v) hq0.le]
    · show q * ∑ ab ∈ diag (M j), wt ab ≤ D * q
      rw [sum_wt_diag]; linarith [mul_le_mul_of_nonneg_left (hM j) hq0.le]
    · show q * ∑ ab ∈ diag Finset.univ, wt ab ≤ (Fintype.card α : ℝ) * q
      rw [sum_wt_diag, Finset.card_univ]; linarith
    · show q * ∑ ab ∈ S k, wt ab ≤ (2 * D) * q
      rw [hwtS]; linarith [mul_le_mul_of_nonneg_left (hSD k) hq0.le]
  have hθ : ∀ r, 0 ≤ θ r := by rintro (v | j | u | k) <;> norm_num [θ]
  have hθ1 : ∀ r, θ r * hh r ≤ 1 := by rintro (v | j | u | k) <;> norm_num [θ, hh]
  -- every counter exponent is at least `3·10⁻⁶ p D`
  have hX : ∀ r, 3 / 10 ^ 6 * (p * D) ≤ Xc T (hh r) (c r) (Δc r) (θ r) := by
    rintro (v | j | u | k)
    · refine le_trans ?_ (Xc_ge T 2 ((25 / 8 * D) * q) (4 * p * D) (7 / 100) (7 / 8 * (p * D))
        (p * (25 / 8 * D) * (2 + 1 / 100)) (by positivity) (by norm_num) (by norm_num) ?_
        (V_le T 2 q (25 / 8 * D) p (1 / 100) hq0.le (by positivity) hT1' (by linarith)))
      · linarith
      · linarith [mul_le_mul_of_nonneg_left hT1' hD0.le]
    · refine le_trans ?_ (Xc_ge T 2 (D * q) (201 / 200 * p * D) (1 / 800) (1 / 200 * (p * D))
        (p * D * (2 + 1 / 1000)) (by positivity) (by norm_num) (by norm_num) ?_
        (V_le T 2 q D p (1 / 1000) hq0.le hD0.le hT1' hDq'))
      · linarith
      · linarith [mul_le_mul_of_nonneg_left hT1' hD0.le]
    · have hα0 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
      refine le_trans ?_ (Xc_ge T 3 ((Fintype.card α : ℝ) * q) (p * Fintype.card α + p * D ^ 2 / 100)
        (1 / 5600) (p * D ^ 2 / 100) (28 * p * D ^ 2) (by positivity) (by norm_num) (by norm_num) ?_
        ((V_le T 3 q (Fintype.card α) p (1 / 2) hq0.le hα0 hT1' (by linarith)).trans ?_))
      · have : 3 / 10 ^ 6 * (p * D) ≤ p * D * D / 1120000 := by linarith [mul_le_mul_of_nonneg_left hD hpD0.le]
        linarith
      · have : (Fintype.card α : ℝ) * q * T ≤ Fintype.card α * p := by linarith [mul_le_mul_of_nonneg_left hT1' hα0]
        linarith
      · push_cast; linarith [mul_le_mul_of_nonneg_left hα hp.le]
    · refine le_trans ?_ (Xc_ge T 2 ((2 * D) * q) (21 / 10 * p * D) (1 / 80) (1 / 10 * (p * D))
        (p * (2 * D) * (2 + 1 / 500)) (by positivity) (by norm_num) (by norm_num) ?_
        (V_le T 2 q (2 * D) p (1 / 500) hq0.le (by positivity) hT1' (by linarith)))
      · linarith
      · linarith [mul_le_mul_of_nonneg_left hT1' hD0.le]
  have hlogpos : 0 < Real.log (32 * D ^ 2) := by linarith
  have hexpc : ∀ r, Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r)) ≤ 1 / (1024 * D ^ 4) := by
    intro r
    have h1 : Real.log ((32 * D ^ 2) ^ 2) ≤ Xc T (hh r) (c r) (Δc r) (θ r) := by
      rw [Real.log_pow]; push_cast
      have := hX r
      linarith
    calc Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r))
        ≤ Real.exp (-Real.log ((32 * D ^ 2) ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (1024 * D ^ 4) := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp; ring
  -- the wedge exponent
  set θw : ℝ := ε / (421 / 100) with hθwd
  have hθw0 : 0 ≤ θw := by positivity
  have hθw1 : θw * (2 * D * q) ≤ 1 / 1000 := by
    have : θw ≤ 1 / 2 := by rw [hθwd, div_le_iff₀ (by norm_num)]; linarith
    have h2 : 2 * D * q ≤ 1 / 500 := by linarith
    have := mul_le_mul this h2 (by positivity) (by norm_num)
    linarith
  have hU0 : U q' T 0 ≤ p := by
    have := U_zero_le (T := T) hq'0 (hq'q.trans hq1)
    have : q' * T ≤ q * T := mul_le_mul_of_nonneg_right hq'q (Nat.cast_nonneg _)
    linarith
  have hU00 : 0 ≤ U q' T 0 := U_nonneg hq'0 (hq'q.trans hq1) 0
  have hTvW : (T : ℝ) * vW q q' (2 / D) T 2 D (21 / 10 * p * D) ≤ 421 / 100 * (p ^ 2 * D) := by
    unfold vW
    have hU2 : U q' T 0 ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hU00 hU0 2
    have e : (T : ℝ) * (21 * D ^ 2 * q ^ 2 + (2 : ℕ) * q * (2 * D * U q' T 0 ^ 2 + D * (2 / D)
        + 21 / 10 * p * D)) = (T * q) * (21 * (q * D ^ 2) + 2 * (2 * D * U q' T 0 ^ 2 + 2
        + 21 / 10 * p * D)) := by
      field_simp; ring
    rw [e, hqD2]
    have hin : 0 ≤ 21 * (1 / 16 : ℝ) + 2 * (2 * D * U q' T 0 ^ 2 + 2 + 21 / 10 * p * D) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_right hT1' hin
    have h2 : p * (21 * (1 / 16 : ℝ) + 2 * (2 * D * U q' T 0 ^ 2 + 2 + 21 / 10 * p * D))
        ≤ p * (21 * (1 / 16 : ℝ) + 2 * (2 * D * p ^ 2 + 2 + 21 / 10 * p * D)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      linarith [mul_le_mul_of_nonneg_left hU2 hD0.le]
    have h3 : p * (2 * (2 * D * p ^ 2)) ≤ 4 / 1000 * (p ^ 2 * D) := by
      have : p * (2 * (2 * D * p ^ 2)) = 4 * p * (p ^ 2 * D) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : p * (21 / 16 + 4) ≤ 6 / 1000 * (p ^ 2 * D) := by
      have : 6 / 1000 * (p ^ 2 * D) = p * (6 / 1000 * (p * D)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hp.le
    linarith
  have hXW : Real.log (32 * D ^ 2) ≤ XW q q' (2 / D) T 2 D (21 / 10 * p * D) θw (ε * p ^ 2 * D) := by
    unfold XW
    have hb : bk (θw * (2 * D * q)) ≤ 1 / 2 + 1 / 1000 := by unfold bk; linarith
    have hb0 : 0 ≤ bk (θw * (2 * D * q)) := bk_nonneg (by positivity)
    have hvW0 : 0 ≤ (T : ℝ) * vW q q' (2 / D) T 2 D (21 / 10 * p * D) := by
      unfold vW; positivity
    have e1 : bk (θw * (2 * D * q)) * θw ^ 2 * ((T : ℝ) * vW q q' (2 / D) T 2 D (21 / 10 * p * D))
        ≤ (1 / 2 + 1 / 1000) * θw ^ 2 * (421 / 100 * (p ^ 2 * D)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) hTvW hvW0 (by positivity)
    have e2 : θw * (ε * p ^ 2 * D) - (1 / 2 + 1 / 1000) * θw ^ 2 * (421 / 100 * (p ^ 2 * D))
        = (100 / 421) * (499 / 1000) * (ε ^ 2 * p ^ 2 * D) := by
      rw [hθwd]; field_simp; ring
    linarith
  have hexpw : Real.exp (-XW q q' (2 / D) T 2 D (21 / 10 * p * D) θw (ε * p ^ 2 * D))
      ≤ 1 / (32 * D ^ 2) := by
    calc Real.exp (-XW q q' (2 / D) T 2 D (21 / 10 * p * D) θw (ε * p ^ 2 * D))
        ≤ Real.exp (-Real.log (32 * D ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (32 * D ^ 2) := by rw [Real.exp_neg, Real.exp_log (by positivity)]; ring
  -- the failure bound
  have hTD : (T : ℝ) + 1 ≤ D ^ 2 := by
    have : (T : ℝ) * q * (16 * D ^ 2) = T := by rw [hqd]; field_simp
    have : (T : ℝ) ≤ 16 * p * D ^ 2 := by linarith [mul_le_mul_of_nonneg_right hT1' (by positivity : (0:ℝ) ≤ 16 * D ^ 2)]
    linarith [mul_le_mul_of_nonneg_left hp1 (sq_nonneg D), mul_le_mul hD hD (by norm_num) (by linarith)]
  have hcard : (Fintype.card (ι ⊕ (ω ⊕ (Unit ⊕ κ))) : ℝ) ≤ 25 * D ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hD hD0.le]
  have hfail : ((T : ℝ) + 1) * ∑ r, Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r))
      + (Fintype.card κ : ℝ) * Real.exp (-XW q q' (2 / D) T 2 D (21 / 10 * p * D) θw
        (ε * p ^ 2 * D)) < 1 := by
    have h1 : ∑ r, Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r))
        ≤ (Fintype.card (ι ⊕ (ω ⊕ (Unit ⊕ κ))) : ℝ) * (1 / (1024 * D ^ 4)) := by
      refine (Finset.sum_le_sum fun r _ => hexpc r).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (Fintype.card (ι ⊕ (ω ⊕ (Unit ⊕ κ))) : ℝ) * (1 / (1024 * D ^ 4))
        ≤ 25 * D ^ 2 * (1 / (1024 * D ^ 4)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    have h3 : ((T : ℝ) + 1) * ∑ r, Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r))
        ≤ D ^ 2 * (25 * D ^ 2 * (1 / (1024 * D ^ 4))) :=
      mul_le_mul hTD (h1.trans h2) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (by positivity)
    have e3 : D ^ 2 * (25 * D ^ 2 * (1 / (1024 * D ^ 4))) = 25 / 1024 := by field_simp
    have h4 : (Fintype.card κ : ℝ) * Real.exp (-XW q q' (2 / D) T 2 D (21 / 10 * p * D) θw
        (ε * p ^ 2 * D)) ≤ 8 * D ^ 2 * (1 / (32 * D ^ 2)) :=
      mul_le_mul hκ hexpw (Real.exp_pos _).le (by positivity)
    have e4 : 8 * D ^ 2 * (1 / (32 * D ^ 2)) = 1 / 4 := by field_simp; ring
    linarith
  have h2q : 2 * q ≤ p := by
    have : 2 * q * D ≤ p * D := by linarith
    exact le_of_mul_le_mul_right this hD0
  have h3q : 3 * q ≤ p ^ 2 := by
    have : 3 * q * D ^ 2 ≤ p ^ 2 * D ^ 2 := by
      rw [show 3 * q * D ^ 2 = 3 * (q * D ^ 2) by ring, hqD2]; linarith [mul_le_mul hpD1 hpD1 (by norm_num) hpD0.le]
    exact le_of_mul_le_mul_right this (by positivity)
  have hUlow : p ^ 2 * (1 - 34 * p) ≤ U q' T 0 ^ 2 - q' ^ 2 * T :=
    U_low p q T hp hp1 hq0 h2q h3q hT1' hT2'
  obtain ⟨y, -, hI, -, hG, hW⟩ := prelim_wedge hS q hq0.le hq1 hL T I hh c Δc θ hH hc hθ hθ1
    (4 * p * D) Sum.inl (fun v => rfl) (fun v => le_rfl) q' hq'0 hq'q hq'Δ S hne 2 hHw D hD0.le
    hSD (21 / 10 * p * D) (fun k => Sum.inr (Sum.inr (Sum.inr k))) (fun k => rfl)
    (fun k => le_rfl) (by positivity) θw (ε * p ^ 2 * D) hθw0 (by linarith) hfail
  set P := y.2.2.1 with hPd
  have hmem : ∀ g, g ∉ y.1 ↔ g ∈ P.biUnion id := by
    intro g; rw [hI.2.2.1]; simp [hPd]
  have hfil : ∀ X : Finset α, X \ y.1 = X.filter (fun g => g ∈ P.biUnion id) := by
    intro X; ext g; rw [Finset.mem_sdiff, Finset.mem_filter, hmem]
  refine ⟨P, fun f hf => hI.2.1 f hf, hI.2.2.2, fun v => ?_, fun j => ?_, ?_, fun k => ?_⟩
  · have := hG (Sum.inl v)
    change cntR (diag (N v)) y.1 ≤ 4 * p * D at this
    rwa [cntR_diag, hfil] at this
  · have := hG (Sum.inr (Sum.inl j))
    change cntR (diag (M j)) y.1 ≤ 201 / 200 * p * D at this
    rwa [cntR_diag, hfil] at this
  · have := hG (Sum.inr (Sum.inr (Sum.inl ())))
    change cntR (diag Finset.univ) y.1 ≤ p * Fintype.card α + p * D ^ 2 / 100 at this
    rw [cntR_diag, hfil, Finset.filter_univ_mem] at this
    exact this
  · have h1 := hW k
    have hf : (S k).filter (fun ab => ab.1 ∉ y.1 ∧ ab.2 ∉ y.1)
        = (S k).filter (fun ab => ab.1 ∈ P.biUnion id ∧ ab.2 ∈ P.biUnion id) :=
      Finset.filter_congr fun ab _ => by rw [hmem, hmem]
    rw [hf] at h1
    have h0 : (0 : ℝ) ≤ (S k).card := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hUlow h0
    linarith

end Inst

end OverfullExplicit.Palette.T10H
