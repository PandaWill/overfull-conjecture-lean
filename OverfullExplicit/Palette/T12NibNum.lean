import OverfullExplicit.Palette.FreedmanT
import OverfullExplicit.Palette.T9Eq
import OverfullExplicit.Palette.Win

/-!
# T12 by a random-matching nibble

A linear 3-uniform hypergraph whose edges (candidates) have one demand vertex and two resource
vertices; every demand has degree `M`, every resource degree `≤ 3M/4`.  With `x = ln D ≥ 66`,
`435 x³ ≤ M ≤ 4D` and at most `32 D²` vertices, there is a matching covering the demands.

The process (`q = 1/(32 D²)`, `r_i = (1-q)^i`, `s_i = 3/20 + 17/20 r_i`,
`p_i = 17/20 q r_i / s_i`, horizon `T` = first `i` with `r_i ≤ 1/40`): select a fully live
candidate `k` of a live demand `j` with probability `q / A_j`, discard a live resource `a` with
probability `p_i - σ_a`.  At good states every live demand dies with hazard exactly `q` and every
live resource with hazard exactly `p_i`, so `s_i²` (demand windows `A_j`) and `r_i s_i` (resource
windows `B_a`) are the exact templates.  The windows stay in `[.939, 1.061]` times their templates
(single-horizon Freedman, `FreedmanT.exists_good_T`); at `T` the residual satisfies the
`4 P ≤ θ` condition of `Greedy.count_cover_P`.

* `rr`, `ss`, `pp`, `TT`, `fv`, `Δv`: the template and its numerics.
* `obs_moments`: the one-step moments of a normalised window (pure real lemma).
* `NSys`, `NSys.Hyp`: the abstract hypergraph; the process `nibK` and its analysis.
* `nib_partial`: the process output (partial matching plus a good residual).
* `nib_cover`: the Sym2 form, a drop-in for `Greedy.count_cover_P`.
-/

namespace OverfullExplicit.Palette.T12Nib

open Finset OverfullExplicit.Palette.T9

/-! ## The template -/

/-- `r_i = (1-q)^i`: the survival of a demand. -/
noncomputable def rr (q : ℝ) (i : ℕ) : ℝ := (1 - q) ^ i
/-- `s_i = 3/20 + 17/20 r_i`: the survival of a resource. -/
noncomputable def ss (q : ℝ) (i : ℕ) : ℝ := 3 / 20 + 17 / 20 * rr q i
/-- `p_i = 17/20 q r_i / s_i`: the hazard of a resource. -/
noncomputable def pp (q : ℝ) (i : ℕ) : ℝ := 17 / 20 * q * rr q i / ss q i

section Template
variable {q : ℝ}

lemma rr_pos (hq1 : q < 1) (i : ℕ) : 0 < rr q i := pow_pos (by linarith) i

lemma rr_le_one (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ℕ) : rr q i ≤ 1 :=
  pow_le_one₀ (by linarith) (by linarith)

lemma rr_succ (i : ℕ) : rr q (i + 1) = rr q i * (1 - q) := pow_succ _ _

lemma rr_zero : rr q 0 = 1 := pow_zero _

lemma rr_anti (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {i j : ℕ} (h : i ≤ j) : rr q j ≤ rr q i :=
  pow_le_pow_of_le_one (by linarith) (by linarith) h

lemma ss_ge (hq1 : q < 1) (i : ℕ) : 3 / 20 ≤ ss q i := by
  unfold ss; have := rr_pos hq1 i; linarith

lemma ss_pos (hq1 : q < 1) (i : ℕ) : 0 < ss q i := lt_of_lt_of_le (by norm_num) (ss_ge hq1 i)

lemma ss_le_one (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ℕ) : ss q i ≤ 1 := by
  unfold ss; have := rr_le_one hq0 hq1 i; linarith

lemma ss_anti (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {i j : ℕ} (h : i ≤ j) : ss q j ≤ ss q i := by
  unfold ss; have := rr_anti hq0 hq1 h; linarith

lemma ss_zero : ss q 0 = 1 := by unfold ss; rw [rr_zero]; norm_num

lemma ss_succ (hq1 : q < 1) (i : ℕ) : ss q (i + 1) = ss q i * (1 - pp q i) := by
  have hs := (ss_pos hq1 i).ne'
  unfold pp
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hs]
  unfold ss; rw [rr_succ]; ring

lemma pp_nonneg (hq0 : 0 ≤ q) (hq1 : q < 1) (i : ℕ) : 0 ≤ pp q i := by
  unfold pp
  have := rr_pos hq1 i
  have := ss_pos hq1 i
  positivity

lemma pp_le (hq0 : 0 ≤ q) (hq1 : q < 1) (i : ℕ) : pp q i ≤ q := by
  unfold pp
  have hr := rr_pos hq1 i
  have hs := ss_pos hq1 i
  rw [div_le_iff₀ hs]
  unfold ss
  nlinarith

open Classical in
/-- The horizon: the first `i` with `r_i ≤ 1/40`. -/
noncomputable def TT (q : ℝ) : ℕ :=
  if h : ∃ i, rr q i ≤ 1 / 40 then Nat.find h else 0

lemma TT_spec (hq0 : 0 < q) (hq1 : q < 1) :
    rr q (TT q) ≤ 1 / 40 ∧ ∀ i < TT q, 1 / 40 < rr q i := by
  classical
  have hex : ∃ i, rr q i ≤ 1 / 40 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := (1 / 40 : ℝ)) (y := 1 - q) (by norm_num)
      (by linarith)
    exact ⟨n, hn.le⟩
  unfold TT
  rw [dif_pos hex]
  refine ⟨Nat.find_spec hex, fun i hi => ?_⟩
  have := Nat.find_min hex hi
  push Not at this
  exact this

lemma TT_pos (hq0 : 0 < q) (hq1 : q < 1) : 1 ≤ TT q := by
  by_contra h
  push Not at h
  have h0 : TT q = 0 := by omega
  have := (TT_spec hq0 hq1).1
  rw [h0, rr_zero] at this
  norm_num at this

lemma rr_TT_ge (hq0 : 0 < q) (hq1 : q < 1) : (1 - q) / 40 < rr q (TT q) := by
  have hT := TT_pos hq0 hq1
  obtain ⟨n, hn⟩ : ∃ n, TT q = n + 1 := ⟨TT q - 1, by omega⟩
  have h1 := (TT_spec hq0 hq1).2 n (by omega)
  rw [hn, rr_succ]
  nlinarith

lemma qTT_le (hq0 : 0 < q) (hq1 : q < 1) : q * TT q ≤ 40 := by
  have hT := TT_pos hq0 hq1
  obtain ⟨n, hn⟩ : ∃ n, TT q = n + 1 := ⟨TT q - 1, by omega⟩
  have h1 := (TT_spec hq0 hq1).2 n (by omega)
  have h2 : rr q n ≤ Real.exp (-(q * n)) := by
    unfold rr
    have h3 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
    calc (1 - q) ^ n ≤ Real.exp (-q) ^ n := pow_le_pow_left₀ (by linarith) h3 n
      _ = Real.exp (-(q * n)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h4 : Real.exp (q * n) < 40 := by
    have h5 : Real.exp (q * n) * Real.exp (-(q * n)) = 1 := by
      rw [← Real.exp_add]; simp
    have h6 : 0 < Real.exp (q * n) := Real.exp_pos _
    nlinarith
  have h7 := Real.add_one_le_exp (q * n)
  rw [hn]; push_cast
  nlinarith

/-- The normalising template: `s_i²` for a demand window (`d = true`), `r_i s_i` for a resource
window. -/
noncomputable def fv (q : ℝ) (d : Bool) (i : ℕ) : ℝ :=
  if d then ss q i ^ 2 else rr q i * ss q i

/-- The one-step ratio of the template. -/
noncomputable def Δv (q : ℝ) (d : Bool) (i : ℕ) : ℝ :=
  if d then (1 - pp q i) ^ 2 else (1 - q) * (1 - pp q i)

lemma fv_succ (hq1 : q < 1) (d : Bool) (i : ℕ) : fv q d (i + 1) = Δv q d i * fv q d i := by
  cases d <;> simp only [fv, Δv, Bool.false_eq_true, if_false, if_true, rr_succ,
    ss_succ hq1] <;> ring

lemma fv_pos (hq1 : q < 1) (d : Bool) (i : ℕ) : 0 < fv q d i := by
  have := rr_pos hq1 i
  have := ss_pos hq1 i
  cases d <;> simp only [fv, Bool.false_eq_true, if_false, if_true] <;> positivity

lemma fv_le_one (hq0 : 0 ≤ q) (hq1 : q < 1) (d : Bool) (i : ℕ) : fv q d i ≤ 1 := by
  have h1 := rr_pos hq1 i
  have h2 := ss_pos hq1 i
  have h3 := rr_le_one hq0 hq1.le i
  have h4 := ss_le_one hq0 hq1.le i
  cases d <;> simp only [fv, Bool.false_eq_true, if_false, if_true] <;> nlinarith

lemma fv_anti (hq0 : 0 ≤ q) (hq1 : q < 1) (d : Bool) {i j : ℕ} (h : i ≤ j) :
    fv q d j ≤ fv q d i := by
  have h1 := rr_pos hq1 j
  have h2 := ss_pos hq1 j
  have h3 := rr_anti hq0 hq1.le h
  have h4 := ss_anti hq0 hq1.le h
  cases d <;> simp only [fv, Bool.false_eq_true, if_false, if_true] <;> nlinarith

lemma fv_zero (d : Bool) : fv q d 0 = 1 := by
  cases d <;> simp [fv, rr_zero, ss_zero]

lemma pp_ge (hq0 : 0 < q) (hq1 : q < 1) {i : ℕ} (hi : i < TT q) : q / 50 ≤ pp q i := by
  have h1 := (TT_spec hq0 hq1).2 i hi
  have hs := ss_pos hq1 i
  have hs1 := ss_le_one hq0.le hq1.le i
  unfold pp
  rw [le_div_iff₀ hs]
  nlinarith

lemma Δv_bounds (hq0 : 0 < q) (hq1 : q < 1) (d : Bool) {i : ℕ} (hi : i < TT q) :
    q / 50 ≤ 1 - Δv q d i ∧ 1 - Δv q d i ≤ 2 * q := by
  have h1 := pp_ge hq0 hq1 hi
  have h2 := pp_le hq0.le hq1 i
  have h3 := pp_nonneg hq0.le hq1 i
  cases d <;> simp only [Δv, Bool.false_eq_true, if_false, if_true] <;> constructor <;> nlinarith

lemma rr_TT_ge' (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) : 249 / 10000 ≤ rr q (TT q) := by
  have := rr_TT_ge hq0 (by linarith)
  linarith

lemma ss_TT_ge (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) : 171 / 1000 ≤ ss q (TT q) := by
  have := rr_TT_ge' hq0 hq1
  unfold ss; linarith

lemma fv_TT_ge (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) (d : Bool) :
    249 / 10000 * (171 / 1000) ≤ fv q d (TT q) := by
  have h1 := rr_TT_ge' hq0 hq1
  have h2 := ss_TT_ge hq0 hq1
  have h3 := rr_le_one hq0.le (by linarith) (TT q)
  have h4 : rr q (TT q) ≤ ss q (TT q) := by unfold ss; linarith
  cases d <;> simp only [fv, Bool.false_eq_true, if_false, if_true] <;> nlinarith

end Template

/-! ## One-step moments of a normalised window -/

set_option maxHeartbeats 1600000 in
/-- **Moments of a normalised window.**  `Y` is the window now, `Y' e` after the event `e`; the
template moves from `f` to `f' = Δ f`.  The drift of `Y` is `Δ Y` up to `-q² Y` and `+q`, the
window loses at most 3 per step, and `Y ≤ 1.061 C f`.  Then `Z = ±(Y/f - C) - η q C i` has
mean increment `≤ 0`, second moment `≤ 4C (1/f' - 1/f)` and increment `≤ 3/f'`. -/
theorem obs_moments {ε : Type*} [Fintype ε] (p : ε → ℝ) (hp0 : ∀ e, 0 ≤ p e)
    (hp1 : ∑ e, p e = 1) (Y : ℝ) (Y' : ε → ℝ) (f f' Δ C q η sg : ℝ)
    (hf' : 0 < f') (hf'1 : f' ≤ 1) (hff : f' = Δ * f)
    (hY0 : 0 ≤ Y) (hYC : Y ≤ 1061 / 1000 * C * f)
    (hL : ∀ e, p e ≠ 0 → Y' e ≤ Y ∧ Y - Y' e ≤ 3)
    (hD1 : (Δ - q ^ 2) * Y ≤ ∑ e, p e * Y' e) (hD2 : ∑ e, p e * Y' e ≤ Δ * Y + q)
    (hq : 0 < q) (hq1 : q ≤ 1 / 1000) (hΔ1 : q / 50 ≤ 1 - Δ) (hΔ2 : 1 - Δ ≤ 2 * q)
    (hC : 0 < C) (hCq : C * q ≤ 1 / 100) (hη : 0 < η) (hη1 : η ≤ 1 / 1000)
    (hηC : 1 ≤ η * C * f') (hqη : 2 * q ≤ η) (hsg : sg = 1 ∨ sg = -1) :
    ∑ e, p e * (sg * (Y' e / f' - Y / f) - η * q * C) ≤ 0 ∧
    ∑ e, p e * (sg * (Y' e / f' - Y / f) - η * q * C) ^ 2 ≤ 4 * C * (1 / f' - 1 / f) ∧
    ∀ e, p e ≠ 0 → sg * (Y' e / f' - Y / f) - η * q * C ≤ 3 / f' := by
  have hΔ0 : 998 / 1000 ≤ Δ := by linarith
  have hΔlt : Δ < 1 := by linarith
  have hf : 0 < f := by
    by_contra h; push Not at h; linarith [mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ Δ)]
  have hYf : Y / f = Δ * Y / f' := by rw [hff]; field_simp
  have h1f : 1 / f = Δ / f' := by rw [hff]; field_simp
  have hfle : f ≤ 1000 / 998 * f' := by rw [hff]; linarith [mul_le_mul_of_nonneg_right hΔ0 hf.le]
  have hYb : Y ≤ 1061 / 998 * C * f' := by
    have := mul_le_mul_of_nonneg_left hfle (by positivity : (0 : ℝ) ≤ 1061 / 1000 * C)
    linarith
  have hCf' : 0 < C * f' := mul_pos hC hf'
  set c0 := η * q * C with hc0
  have hc00 : 0 ≤ c0 := by positivity
  set m := ∑ e, p e * (Y' e / f' - Y / f) with hmdef
  have hd : ∀ e, Y' e / f' - Y / f = (Y' e - Δ * Y) / f' := by
    intro e; rw [hYf]; ring
  have hm : m * f' = ∑ e, p e * Y' e - Δ * Y := by
    rw [hmdef, Finset.sum_mul]
    have : ∀ e, p e * (Y' e / f' - Y / f) * f' = p e * Y' e - p e * (Δ * Y) := by
      intro e; rw [hd]; field_simp
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  -- |m| ≤ c0
  have hqY : q * Y ≤ η * C * f' := by
    calc q * Y ≤ q * (1061 / 998 * C * f') := mul_le_mul_of_nonneg_left hYb hq.le
      _ = (q * (1061 / 998)) * (C * f') := by ring
      _ ≤ η * (C * f') := mul_le_mul_of_nonneg_right (by linarith) hCf'.le
      _ = η * C * f' := by ring
  have hmu : m ≤ c0 := by
    have h1 : m * f' ≤ c0 * f' := by
      rw [hm, hc0]
      have : q ≤ η * q * C * f' := by linarith [mul_le_mul_of_nonneg_left hηC hq.le]
      linarith
    exact le_of_mul_le_mul_right h1 hf'
  have hml : -c0 ≤ m := by
    have h1 : -c0 * f' ≤ m * f' := by
      rw [hm, hc0]
      have : q ^ 2 * Y ≤ η * q * C * f' := by linarith [mul_le_mul_of_nonneg_left hqY hq.le]
      linarith
    exact le_of_mul_le_mul_right h1 hf'
  have hsm : -c0 ≤ sg * m ∧ sg * m ≤ c0 := by
    rcases hsg with rfl | rfl <;> constructor <;> linarith
  have hsum : ∑ e, p e * (sg * (Y' e / f' - Y / f) - c0) = sg * m - c0 := by
    have : ∀ e, p e * (sg * (Y' e / f' - Y / f) - c0)
        = sg * (p e * (Y' e / f' - Y / f)) - c0 * p e := by intro e; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1]; ring
  refine ⟨by rw [hsum]; linarith [hsm.2], ?_, ?_⟩
  · -- the second moment
    have hsg2 : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have hsq : ∀ e, p e * (sg * (Y' e / f' - Y / f) - c0) ^ 2
        = p e * (Y' e / f' - Y / f) ^ 2 - 2 * c0 * sg * (p e * (Y' e / f' - Y / f))
          + c0 ^ 2 * p e := by
      intro e
      have : (sg * (Y' e / f' - Y / f) - c0) ^ 2
          = sg ^ 2 * (Y' e / f' - Y / f) ^ 2 - 2 * c0 * sg * (Y' e / f' - Y / f) + c0 ^ 2 := by
        ring
      rw [this, hsg2]; ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1,
      ← hmdef]
    set g := 1 - Δ with hg
    have hg0 : 0 < g := by linarith
    set a := g * Y with ha
    have ha0 : 0 ≤ a := mul_nonneg hg0.le hY0
    have hpt : ∀ e, p e * (Y' e / f' - Y / f) ^ 2 ≤ p e * ((a ^ 2 + 3 * (Y - Y' e)) / f' ^ 2) := by
      intro e
      by_cases h0 : p e = 0
      · rw [h0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (hp0 e)
        obtain ⟨hl1, hl2⟩ := hL e h0
        have : Y' e / f' - Y / f = (a - (Y - Y' e)) / f' := by rw [hd, ha, hg]; ring
        rw [this, div_pow]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hl0 : 0 ≤ Y - Y' e := by linarith
        linarith [mul_nonneg ha0 hl0, mul_le_mul_of_nonneg_left hl2 hl0]
    have hS1 : ∑ e, p e * (Y' e / f' - Y / f) ^ 2
        ≤ (a ^ 2 + 3 * (Y - ∑ e, p e * Y' e)) / f' ^ 2 := by
      refine (Finset.sum_le_sum fun e _ => hpt e).trans (le_of_eq ?_)
      have : ∀ e, p e * ((a ^ 2 + 3 * (Y - Y' e)) / f' ^ 2)
          = (p e * (a ^ 2 + 3 * Y) - 3 * (p e * Y' e)) / f' ^ 2 := by intro e; ring
      simp_rw [this]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, ← Finset.mul_sum]
      ring
    have hS2 : Y - ∑ e, p e * Y' e ≤ (g + q ^ 2) * Y := by rw [hg]; linarith
    have hS3 : -(2 * c0 * sg * m) ≤ 2 * c0 ^ 2 := by linarith [mul_nonneg hc00 (by linarith [hsm.1] : (0:ℝ) ≤ sg * m + c0)]
    -- the numerics
    have hq2 : q ^ 2 ≤ 50 * q * g := by linarith [mul_le_mul_of_nonneg_left hΔ1 hq.le]
    have hT1 : a ^ 2 ≤ g * (C * f') * (23 / 1000) := by
      have h1 : a ^ 2 ≤ g * (2 * q) * Y ^ 2 := by
        rw [ha, mul_pow]
        have : g ^ 2 ≤ g * (2 * q) := by linarith [mul_le_mul_of_nonneg_left hΔ2 hg0.le]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg Y)
      have h2 : Y ^ 2 ≤ (1061 / 998 * C * f') ^ 2 := pow_le_pow_left₀ hY0 hYb 2
      have h3 : g * (2 * q) * (1061 / 998 * C * f') ^ 2
          = g * (C * f') * (2 * (1061 / 998) ^ 2 * (C * q) * f') := by ring
      have h4 : 2 * (1061 / 998) ^ 2 * (C * q) * f' ≤ 23 / 1000 := by
        have : (C * q) * f' ≤ 1 / 100 := by linarith [mul_le_mul_of_nonneg_left hf'1 (mul_pos hC hq).le]
        linarith
      have h5 : 0 ≤ g * (C * f') := by positivity
      calc a ^ 2 ≤ g * (2 * q) * Y ^ 2 := h1
        _ ≤ g * (2 * q) * (1061 / 998 * C * f') ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = g * (C * f') * (2 * (1061 / 998) ^ 2 * (C * q) * f') := h3
        _ ≤ g * (C * f') * (23 / 1000) := mul_le_mul_of_nonneg_left h4 h5
    have hT2 : 3 * ((g + q ^ 2) * Y) ≤ g * (C * f') * (335 / 100) := by
      have h1 : g + q ^ 2 ≤ g * (105 / 100) := by linarith [mul_le_mul_of_nonneg_left hq1 hg0.le]
      have h2 : (g + q ^ 2) * Y ≤ g * (105 / 100) * (1061 / 998 * C * f') := by
        calc (g + q ^ 2) * Y ≤ g * (105 / 100) * Y := mul_le_mul_of_nonneg_right h1 hY0
          _ ≤ g * (105 / 100) * (1061 / 998 * C * f') :=
              mul_le_mul_of_nonneg_left hYb (by positivity)
      linarith [mul_nonneg hg0.le hCf'.le]
    have hT3 : 3 * c0 ^ 2 * f' ^ 2 ≤ g * (C * f') * (1 / 100) := by
      rw [hc0]
      have h1 : (η * q * C) ^ 2 * f' ^ 2 = (η ^ 2 * f') * (q ^ 2) * (C * (C * f')) := by ring
      have h2 : C * (C * f') * q ^ 2 ≤ C * (C * f') * (50 * q * g) :=
        mul_le_mul_of_nonneg_left hq2 (by positivity)
      have h3 : η ^ 2 * f' ≤ 1 / 1000000 := by
        have : η ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hη.le hη1 2
        linarith [mul_le_mul_of_nonneg_left hf'1 (sq_nonneg η)]
      have h4 : C * (C * f') * (50 * q * g) = g * (C * f') * (50 * (C * q)) := by ring
      have h5 : 50 * (C * q) ≤ 1 / 2 := by linarith
      have h6 : 0 ≤ g * (C * f') := by positivity
      have h7 : C * (C * f') * q ^ 2 ≤ g * (C * f') * (1 / 2) := by
        rw [h4] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left h5 h6)
      have h8 : 0 ≤ C * (C * f') * q ^ 2 := by positivity
      calc 3 * (η * q * C) ^ 2 * f' ^ 2 = 3 * (η ^ 2 * f') * (C * (C * f') * q ^ 2) := by
            ring
        _ ≤ 3 * (1 / 1000000) * (g * (C * f') * (1 / 2)) := by
            apply mul_le_mul (by linarith) h7 h8 (by norm_num)
        _ ≤ g * (C * f') * (1 / 100) := by linarith
    have hgoal : (a ^ 2 + 3 * (Y - ∑ e, p e * Y' e)) / f' ^ 2 + 3 * c0 ^ 2
        ≤ 4 * C * (1 / f' - 1 / f) := by
      rw [h1f]
      have hR : 4 * C * (1 / f' - Δ / f') = (4 * C * g * f') / f' ^ 2 := by
        rw [hg]; field_simp
      have hL' : (a ^ 2 + 3 * (Y - ∑ e, p e * Y' e)) / f' ^ 2 + 3 * c0 ^ 2
          = (a ^ 2 + 3 * (Y - ∑ e, p e * Y' e) + 3 * c0 ^ 2 * f' ^ 2) / f' ^ 2 := by
        field_simp
      rw [hR, hL']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [mul_nonneg hg0.le hCf'.le]
    linarith
  · intro e he
    obtain ⟨hl1, hl2⟩ := hL e he
    rw [hd]
    have h1 : (1 - Δ) * Y ≤ 3 := by
      have : (1 - Δ) * Y ≤ 2 * q * (1061 / 998 * C * f') := by
        apply mul_le_mul hΔ2 hYb hY0 (by positivity)
      linarith [mul_le_mul_of_nonneg_left hf'1 (mul_pos hC hq).le]
    rcases hsg with rfl | rfl
    · have : (Y' e - Δ * Y) / f' ≤ 3 / f' := div_le_div_of_nonneg_right (by linarith) hf'.le
      linarith
    · have : -((Y' e - Δ * Y) / f') ≤ 3 / f' := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hY0 (by linarith : (0:ℝ) ≤ 1 - Δ)]) hf'.le
      linarith

end OverfullExplicit.Palette.T12Nib
