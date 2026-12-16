import OverfullExplicit.Palette.T10HTail

/-!
# T10HWedge: the wedge product submartingale of the packing reserve

Steps H5, H6 and H7.  A *wedge family* is a finite set `S` of pairs of distinct edges
`(a, b)` (for the T12 target `e = uv`: the pairs `(uz, vz)`).  With `q' ≤ q (1 - 2 Δ W)` (the
lower hazard under the degree stop `DegG N Δ`) and

  `U j = 1 - (1 - q')^(T - j)`  (`U T = 0`, `U j = q' + (1 - q') U (j+1)`),

a live edge scores `U (clock)` and a dead edge scores `1`; `PhiW S x = ∑_{(a,b) ∈ S} sc a * sc b`.
At the final clock `T` this is the number of wedges with both edges dead (`PhiW_T`), at time `0`
it is `|S| U₀²`.

* `wedge_drift`: `E[PhiW'] ≥ PhiW - |S| q'²` (exact algebra).
* `wedge_step`: `ZW = -PhiW - |S| q'² clock` has mean increment `≤ 0`, increments `≤ 2 |S| q'`
  and second moment `≤ 21 |S|² q² + h q (2 |S| U(j+1)² + |S| W + Δ2)` when every triangle meets
  `≤ h` wedges and at most `Δ2` wedges are touched (the second stop rule R2, a counter of H2).
* `pr_wedge`, `prelim_wedge`: the combined Freedman bound with H2's counters (degree stop R1 and
  the wedge stop R2 among them) and the final wedge counts
  `#{both dead} ≥ |S| U₀² - |S| q'² T - λ`.
-/

namespace OverfullExplicit.Palette.T10H

open Finset OverfullExplicit.Palette.T9 OverfullExplicit.Palette.T9Eq
  OverfullExplicit.Palette.Freedman

/-! ## The score sequence -/

/-- `U j = 1 - (1 - q')^(T - j)`. -/
noncomputable def U (q' : ℝ) (T j : ℕ) : ℝ := 1 - (1 - q') ^ (T - j)

section U
variable {q' : ℝ} {T : ℕ}

theorem U_succ {j : ℕ} (hj : j < T) : U q' T j = q' + (1 - q') * U q' T (j + 1) := by
  unfold U
  rw [show T - j = (T - (j + 1)) + 1 by omega, pow_succ]
  ring

theorem U_T : U q' T T = 0 := by simp [U]

theorem U_nonneg (h0 : 0 ≤ q') (h1 : q' ≤ 1) (j : ℕ) : 0 ≤ U q' T j := by
  unfold U
  have := pow_le_one₀ (n := T - j) (by linarith : 0 ≤ 1 - q') (by linarith)
  linarith

theorem U_le_one (h0 : 0 ≤ q') (h1 : q' ≤ 1) (j : ℕ) : U q' T j ≤ 1 := by
  unfold U
  have := pow_nonneg (n := T - j) (by linarith : 0 ≤ 1 - q')
  linarith

theorem U_anti (h0 : 0 ≤ q') (h1 : q' ≤ 1) {i j : ℕ} (hij : i ≤ j) : U q' T j ≤ U q' T i := by
  unfold U
  have := pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - q') (by linarith : 1 - q' ≤ 1)
    (show T - j ≤ T - i by omega)
  linarith

/-- `u - u' = q' (1 - u') ≤ q'`. -/
theorem U_gap (h0 : 0 ≤ q') (h1 : q' ≤ 1) {j : ℕ} (hj : j < T) :
    0 ≤ U q' T j - U q' T (j + 1) ∧ U q' T j - U q' T (j + 1) ≤ q' := by
  rw [U_succ hj]
  have := U_nonneg (T := T) h0 h1 (j + 1)
  have := U_le_one (T := T) h0 h1 (j + 1)
  constructor <;> nlinarith

/-- Bernoulli: `U₀ ≤ q' T`. -/
theorem U_zero_le (h0 : 0 ≤ q') (h1 : q' ≤ 1) : U q' T 0 ≤ q' * T := by
  unfold U
  have := one_add_mul_le_pow (a := -q') (by linarith) T
  rw [Nat.sub_zero, ← sub_eq_add_neg] at *
  linarith

/-- `U₀ ≥ q' T - (q' T)² / 2`. -/
theorem U_zero_ge (h0 : 0 ≤ q') (h1 : q' ≤ 1) : q' * T - (q' * T) ^ 2 / 2 ≤ U q' T 0 := by
  unfold U
  rw [Nat.sub_zero]
  have e1 : (1 - q') ^ T ≤ Real.exp (-q') ^ T :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q')]) T
  rw [← Real.exp_nat_mul] at e1
  have e2 := Freedman.exp_le_quad_neg (t := (T : ℝ) * -q') (by
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    nlinarith)
  have : ((T : ℝ) * -q') ^ 2 = (q' * T) ^ 2 := by ring
  linarith

end U

/-! ## Pointwise algebra of one wedge -/

section Alg

/-- The pointwise facts about one wedge at one event: the hit part `r = P' - P0` and the
decay part `P0 - P`. -/
theorem wedge_pt (la lb ka kb : Prop) [Decidable la] [Decidable lb] [Decidable ka]
    [Decidable kb] (u u' : ℝ) (h0 : 0 ≤ u') (h1 : u' ≤ u) (h2 : u ≤ 1) :
    let P' := (if la ∧ ¬ka then u' else 1) * (if lb ∧ ¬kb then u' else 1)
    let P0 := (if la then u' else 1) * (if lb then u' else 1)
    let P := (if la then u else 1) * (if lb then u else 1)
    0 ≤ P' - P0 ∧
    P' - P0 ≤ (if la ∧ ka then 1 else 0) + (if lb ∧ kb then 1 else 0) ∧
    (P' - P0) ^ 2 ≤ u' ^ 2 * ((if la ∧ ka then 1 else 0) + (if lb ∧ kb then 1 else 0))
      + (if la ∧ lb ∧ ka ∧ kb then 1 else 0)
      + (if la ∧ lb then 0 else 1) * ((if la ∧ ka then 1 else 0) + (if lb ∧ kb then 1 else 0)) ∧
    (¬ ka → ¬ kb → P' - P0 = 0) ∧
    |P0 - P| ≤ 2 * (u - u') := by
  intro P' P0 P
  have hu1 : u' ≤ 1 := h1.trans h2
  by_cases a : la <;> by_cases b : lb <;> by_cases c : ka <;> by_cases d : kb <;>
    simp only [P', P0, P, a, b, c, d, true_and, and_true, not_true, not_false_eq_true,
      and_false, false_and, if_true, if_false, one_mul, mul_one, and_self] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intros; contradiction)
    | (intros; ring1)
    | (rw [abs_le]; constructor <;> nlinarith)
    | nlinarith
    | nlinarith [mul_nonneg h0 h0, mul_le_one₀ hu1 h0 hu1, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr (mul_le_one₀ hu1 h0 hu1))]
    | norm_num

end Alg

/-! ## One tick of a wedge family -/

section Dist
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {W : ℝ}

/-- The score of an edge: `U (clock)` if live, `1` if dead. -/
noncomputable def scW (q' : ℝ) {T : ℕ} (x : St α T) (g : α) : ℝ :=
  if g ∈ x.1 then U q' T (ck x) else 1

/-- The wedge product potential. -/
noncomputable def PhiW (q' : ℝ) (S : Finset (α × α)) {T : ℕ} (x : St α T) : ℝ :=
  ∑ ab ∈ S, scW q' x ab.1 * scW q' x ab.2

/-- The compensated (negated) potential: a supermartingale under the stop rules. -/
noncomputable def ZW (q' : ℝ) (S : Finset (α × α)) {T : ℕ} (x : St α T) : ℝ :=
  -PhiW q' S x - (S.card : ℝ) * q' ^ 2 * (ck x : ℝ)

omit [Fintype α] in
theorem scW_nx (q' : ℝ) {T : ℕ} {x : St α T} (hT : ck x < T) (ev : Ev α) (g : α) :
    scW q' (nx T x ev) g = if (g ∈ x.1 ∧ ¬ g ∈ ks ev) then U q' T (ck x + 1) else 1 := by
  unfold scW
  rw [ck_nx hT ev]
  by_cases h : g ∈ x.1 ∧ ¬ g ∈ ks ev
  · rw [if_pos h, if_pos (show g ∈ (nx T x ev).1 from Finset.mem_sdiff.mpr h)]
  · rw [if_neg h, if_neg (show g ∉ (nx T x ev).1 from fun h' => h (Finset.mem_sdiff.mp h'))]

omit [Fintype α] in
theorem scW_nx_live (q' : ℝ) {T : ℕ} {x : St α T} (hT : ck x < T) (ev : Ev α) {g : α}
    (hg : g ∈ x.1) : scW q' (nx T x ev) g
      = U q' T (ck x + 1) + (1 - U q' T (ck x + 1)) * (if g ∈ ks ev then 1 else 0) := by
  rw [scW_nx q' hT]
  by_cases h : g ∈ ks ev <;> simp [h, hg]

omit [Fintype α] in
theorem scW_nx_dead (q' : ℝ) {T : ℕ} {x : St α T} (hT : ck x < T) (ev : Ev α) {g : α}
    (hg : g ∉ x.1) : scW q' (nx T x ev) g = 1 := by
  rw [scW_nx q' hT]; simp [hg]

theorem sum_lin3 {ε : Type*} [Fintype ε] (p f g : ε → ℝ) (c d e : ℝ) :
    ∑ i, p i * (c + d * f i + e * g i)
      = c * ∑ i, p i + d * ∑ i, p i * f i + e * ∑ i, p i * g i := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Drift of one wedge**: with every live edge dying with probability
`≥ q'`, `E[P'] ≥ P - q'²`. -/
theorem wedge_drift1 (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (hL : q * Fintype.card α ≤ 1)
    {T : ℕ} (x : St α T) (hT : ck x < T) (q' : ℝ) (h0 : 0 ≤ q') (h1 : q' ≤ 1)
    (hhaz : ∀ g ∈ x.1, q' ≤ ∑ ev, pPS 𝒯 w q x ev * (if g ∈ ks ev then 1 else 0)) (a b : α) :
    scW q' x a * scW q' x b - q' ^ 2
      ≤ ∑ ev, pPS 𝒯 w q x ev * (scW q' (nx T x ev) a * scW q' (nx T x ev) b) := by
  set p := pPS 𝒯 w q x with hpd
  have hp0 : ∀ ev, 0 ≤ p ev := pP_nonneg hS q hq x.1 hL
  have hp1 : ∑ ev, p ev = 1 := pP_sum_one q x.1
  set u' := U q' T (ck x + 1) with hu'
  have hu0 : 0 ≤ u' := U_nonneg h0 h1 _
  have hu1 : u' ≤ 1 := U_le_one h0 h1 _
  have hu : U q' T (ck x) = q' + (1 - q') * u' := U_succ hT
  set ia : Ev α → ℝ := fun ev => if a ∈ ks ev then 1 else 0 with hia
  set ib : Ev α → ℝ := fun ev => if b ∈ ks ev then 1 else 0 with hib
  have hia0 : ∀ ev, 0 ≤ ia ev := fun ev => by simp only [hia]; split_ifs <;> norm_num
  have hib0 : ∀ ev, 0 ≤ ib ev := fun ev => by simp only [hib]; split_ifs <;> norm_num
  by_cases ha : a ∈ x.1 <;> by_cases hb : b ∈ x.1
  · have hpa := hhaz a ha
    have hpb := hhaz b hb
    have hpt : ∀ ev, p ev * (u' ^ 2 + u' * (1 - u') * ia ev + u' * (1 - u') * ib ev)
        ≤ p ev * (scW q' (nx T x ev) a * scW q' (nx T x ev) b) := by
      intro ev
      rw [scW_nx_live q' hT ev ha, scW_nx_live q' hT ev hb]
      apply mul_le_mul_of_nonneg_left _ (hp0 ev)
      have := mul_nonneg (hia0 ev) (hib0 ev)
      have : 0 ≤ (1 - u') ^ 2 * (ia ev * ib ev) := mul_nonneg (sq_nonneg _) this
      nlinarith
    refine le_trans ?_ (Finset.sum_le_sum fun ev _ => hpt ev)
    rw [sum_lin3, hp1]
    simp only [scW, ha, hb, if_true]
    rw [hu]
    have hd : 0 ≤ u' * (1 - u') := mul_nonneg hu0 (by linarith)
    have e1 := mul_le_mul_of_nonneg_left hpa hd
    have e2 := mul_le_mul_of_nonneg_left hpb hd
    nlinarith [sq_nonneg (1 - u'), mul_nonneg (sq_nonneg q') (sq_nonneg (1 - u')),
      show (1 - u') ^ 2 ≤ 1 by nlinarith]
  · have hpa := hhaz a ha
    have hpt : ∀ ev, p ev * (scW q' (nx T x ev) a * scW q' (nx T x ev) b)
        = p ev * (u' + (1 - u') * ia ev + 0 * ia ev) := by
      intro ev
      rw [scW_nx_live q' hT ev ha, scW_nx_dead q' hT ev hb]; ring
    rw [Finset.sum_congr rfl fun ev _ => hpt ev, sum_lin3, hp1]
    simp only [scW, ha, hb, if_true, if_false, mul_one]
    rw [hu]
    have := mul_le_mul_of_nonneg_left hpa (by linarith : 0 ≤ 1 - u')
    nlinarith [sq_nonneg q']
  · have hpb := hhaz b hb
    have hpt : ∀ ev, p ev * (scW q' (nx T x ev) a * scW q' (nx T x ev) b)
        = p ev * (u' + (1 - u') * ib ev + 0 * ib ev) := by
      intro ev
      rw [scW_nx_dead q' hT ev ha, scW_nx_live q' hT ev hb]; ring
    rw [Finset.sum_congr rfl fun ev _ => hpt ev, sum_lin3, hp1]
    simp only [scW, ha, hb, if_true, if_false, one_mul]
    rw [hu]
    have := mul_le_mul_of_nonneg_left hpb (by linarith : 0 ≤ 1 - u')
    nlinarith [sq_nonneg q']
  · have hpt : ∀ ev, p ev * (scW q' (nx T x ev) a * scW q' (nx T x ev) b)
        = p ev * (1 + 0 * ia ev + 0 * ia ev) := by
      intro ev
      rw [scW_nx_dead q' hT ev ha, scW_nx_dead q' hT ev hb]; ring
    rw [Finset.sum_congr rfl fun ev _ => hpt ev, sum_lin3, hp1]
    simp only [scW, ha, hb, if_false]
    nlinarith [sq_nonneg q']

/-- The hit part of one wedge at one event: `P' - P0` (`P0`: every live edge survives). -/
noncomputable def rW (q' : ℝ) {T : ℕ} (x : St α T) (ev : Ev α) (ab : α × α) : ℝ :=
  scW q' (nx T x ev) ab.1 * scW q' (nx T x ev) ab.2
    - (if ab.1 ∈ x.1 then U q' T (ck x + 1) else 1) * (if ab.2 ∈ x.1 then U q' T (ck x + 1) else 1)

/-- The decay part of one wedge: `P0 - P`. -/
noncomputable def aW (q' : ℝ) {T : ℕ} (x : St α T) (ab : α × α) : ℝ :=
  (if ab.1 ∈ x.1 then U q' T (ck x + 1) else 1) * (if ab.2 ∈ x.1 then U q' T (ck x + 1) else 1)
    - scW q' x ab.1 * scW q' x ab.2

theorem sum_lin4 {ε : Type*} [Fintype ε] (p f g k : ε → ℝ) (d e : ℝ) :
    ∑ i, p i * (d * f i + e * g i + k i)
      = d * ∑ i, p i * f i + e * ∑ i, p i * g i + ∑ i, p i * k i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem E_ind_live (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (hL : q * Fintype.card α ≤ 1)
    (L : Finset α) (a : α) :
    0 ≤ ∑ ev, pP 𝒯 w q L ev * (if a ∈ L ∧ a ∈ ks ev then 1 else 0) ∧
    ∑ ev, pP 𝒯 w q L ev * (if a ∈ L ∧ a ∈ ks ev then 1 else 0) ≤ if a ∈ L then q else 0 := by
  have hp0 := pP_nonneg hS q hq L hL
  refine ⟨Finset.sum_nonneg fun ev _ => mul_nonneg (hp0 ev) (by split_ifs <;> norm_num), ?_⟩
  by_cases ha : a ∈ L
  · simp only [ha, true_and, if_true]; exact hazard_le hS q hq L ha
  · simp [ha]

/-- First and second moments of the hit part of one wedge. -/
theorem wedge_mom (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (hL : q * Fintype.card α ≤ 1)
    {T : ℕ} (x : St α T) (hT : ck x < T) (q' : ℝ) (h0 : 0 ≤ q') (h1 : q' ≤ 1)
    (ab : α × α) (hab : ab.1 ≠ ab.2) :
    (∀ ev, 0 ≤ rW q' x ev ab) ∧
    (∀ ev, ¬ ab.1 ∈ ks ev → ¬ ab.2 ∈ ks ev → rW q' x ev ab = 0) ∧
    ∑ ev, pPS 𝒯 w q x ev * rW q' x ev ab ≤ 2 * q ∧
    ∑ ev, pPS 𝒯 w q x ev * rW q' x ev ab ^ 2
      ≤ 2 * q * U q' T (ck x + 1) ^ 2 + q * W
        + q * (if ab.1 ∈ x.1 ∧ ab.2 ∈ x.1 then 0 else 1) ∧
    |aW q' x ab| ≤ 2 * q' := by
  set u := U q' T (ck x) with hu
  set u' := U q' T (ck x + 1) with hu'
  have hu0 : 0 ≤ u' := U_nonneg h0 h1 _
  have hgap := U_gap (T := T) h0 h1 hT
  have hu1 : u ≤ 1 := U_le_one h0 h1 _
  have hpt := fun ev => wedge_pt (ab.1 ∈ x.1) (ab.2 ∈ x.1) (ab.1 ∈ ks ev) (ab.2 ∈ ks ev) u u'
    hu0 (by linarith [hgap.1]) hu1
  have hr : ∀ ev, rW q' x ev ab = (if ab.1 ∈ x.1 ∧ ¬ab.1 ∈ ks ev then u' else 1)
      * (if ab.2 ∈ x.1 ∧ ¬ab.2 ∈ ks ev then u' else 1)
      - (if ab.1 ∈ x.1 then u' else 1) * (if ab.2 ∈ x.1 then u' else 1) := by
    intro ev; unfold rW; rw [scW_nx q' hT, scW_nx q' hT]
  have hp0 := pP_nonneg hS q hq x.1 hL
  have hp1 := pP_sum_one (𝒯 := 𝒯) (w := w) q x.1
  obtain ⟨Ea0, Ea⟩ := E_ind_live hS q hq hL x.1 ab.1
  obtain ⟨Eb0, Eb⟩ := E_ind_live hS q hq hL x.1 ab.2
  have hW0 := hS.W0
  have Eab : ∑ ev, pP 𝒯 w q x.1 ev
      * (if ab.1 ∈ x.1 ∧ ab.2 ∈ x.1 ∧ ab.1 ∈ ks ev ∧ ab.2 ∈ ks ev then 1 else 0) ≤ q * W := by
    refine le_trans (Finset.sum_le_sum fun ev _ => ?_) (pair_death hS q hq x.1 hab)
    apply mul_le_mul_of_nonneg_left _ (hp0 ev)
    by_cases h : ab.1 ∈ x.1 ∧ ab.2 ∈ x.1 ∧ ab.1 ∈ ks ev ∧ ab.2 ∈ ks ev
    · rw [if_pos h, if_pos ⟨h.2.2.1, h.2.2.2⟩]
    · rw [if_neg h]; split_ifs <;> norm_num
  have hqa : (if ab.1 ∈ x.1 then q else 0) ≤ q := by split_ifs <;> linarith
  have hqb : (if ab.2 ∈ x.1 then q else 0) ≤ q := by split_ifs <;> linarith
  refine ⟨fun ev => by rw [hr]; exact (hpt ev).1, fun ev h1 h2 => by rw [hr]; exact (hpt ev).2.2.2.1 h1 h2,
    ?_, ?_, ?_⟩
  · unfold pPS
    have : ∀ ev, pP 𝒯 w q x.1 ev * rW q' x ev ab ≤ pP 𝒯 w q x.1 ev *
        (1 * (if ab.1 ∈ x.1 ∧ ab.1 ∈ ks ev then 1 else 0)
          + 1 * (if ab.2 ∈ x.1 ∧ ab.2 ∈ ks ev then 1 else 0) + 0) := by
      intro ev
      apply mul_le_mul_of_nonneg_left _ (hp0 ev)
      rw [hr]; have := (hpt ev).2.1; linarith
    refine (Finset.sum_le_sum fun ev _ => this ev).trans ?_
    rw [sum_lin4]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    linarith
  · unfold pPS
    set tt : ℝ := if ab.1 ∈ x.1 ∧ ab.2 ∈ x.1 then 0 else 1 with htt
    have : ∀ ev, pP 𝒯 w q x.1 ev * rW q' x ev ab ^ 2 ≤ pP 𝒯 w q x.1 ev *
        ((u' ^ 2 + tt) * (if ab.1 ∈ x.1 ∧ ab.1 ∈ ks ev then 1 else 0)
          + (u' ^ 2 + tt) * (if ab.2 ∈ x.1 ∧ ab.2 ∈ ks ev then 1 else 0)
          + (if ab.1 ∈ x.1 ∧ ab.2 ∈ x.1 ∧ ab.1 ∈ ks ev ∧ ab.2 ∈ ks ev then 1 else 0)) := by
      intro ev
      apply mul_le_mul_of_nonneg_left _ (hp0 ev)
      rw [hr]; have := (hpt ev).2.2.1; rw [htt]; linarith
    refine (Finset.sum_le_sum fun ev _ => this ev).trans ?_
    rw [sum_lin4]
    by_cases hl : ab.1 ∈ x.1 ∧ ab.2 ∈ x.1
    · have htt0 : tt = 0 := by rw [htt, if_pos hl]
      rw [htt0]
      have : u' ^ 2 * (∑ ev, pP 𝒯 w q x.1 ev * (if ab.1 ∈ x.1 ∧ ab.1 ∈ ks ev then 1 else 0))
          ≤ u' ^ 2 * q := mul_le_mul_of_nonneg_left (Ea.trans hqa) (sq_nonneg _)
      have : u' ^ 2 * (∑ ev, pP 𝒯 w q x.1 ev * (if ab.2 ∈ x.1 ∧ ab.2 ∈ ks ev then 1 else 0))
          ≤ u' ^ 2 * q := mul_le_mul_of_nonneg_left (Eb.trans hqb) (sq_nonneg _)
      nlinarith
    · have htt1 : tt = 1 := by rw [htt, if_neg hl]
      rw [htt1]
      have hz : ∑ ev, pP 𝒯 w q x.1 ev
          * (if ab.1 ∈ x.1 ∧ ab.2 ∈ x.1 ∧ ab.1 ∈ ks ev ∧ ab.2 ∈ ks ev then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun ev _ => ?_
        rw [if_neg (fun h => hl ⟨h.1, h.2.1⟩)]; ring
      rw [hz]
      have hsum : (∑ ev, pP 𝒯 w q x.1 ev * (if ab.1 ∈ x.1 ∧ ab.1 ∈ ks ev then 1 else 0))
          + (∑ ev, pP 𝒯 w q x.1 ev * (if ab.2 ∈ x.1 ∧ ab.2 ∈ ks ev then 1 else 0)) ≤ q := by
        by_cases ha : ab.1 ∈ x.1
        · have hb : ab.2 ∉ x.1 := fun hb => hl ⟨ha, hb⟩
          rw [if_neg hb] at Eb; rw [if_pos ha] at Ea; linarith
        · rw [if_neg ha] at Ea; linarith
      have h2 : 0 ≤ u' ^ 2 + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hsum h2
      have hu'1 : u' ≤ 1 := by linarith [hgap.1]
      nlinarith [mul_nonneg hq (sq_nonneg u')]
  · unfold aW
    have := (hpt none).2.2.2.2
    have e : (if ab.1 ∈ x.1 then u else 1) * (if ab.2 ∈ x.1 then u else 1)
        = scW q' x ab.1 * scW q' x ab.2 := by simp only [scW, hu]
    rw [← e]
    linarith [hgap.2]

omit [Fintype α] in
theorem ZW_step (q' : ℝ) (S : Finset (α × α)) {T : ℕ} {x : St α T} (hT : ck x < T)
    (ev : Ev α) :
    ZW q' S (nx T x ev) - ZW q' S x
      = -((∑ ab ∈ S, aW q' x ab) + (S.card : ℝ) * q' ^ 2) - ∑ ab ∈ S, rW q' x ev ab := by
  have e : ∀ ab : α × α, scW q' (nx T x ev) ab.1 * scW q' (nx T x ev) ab.2
      - scW q' x ab.1 * scW q' x ab.2 = aW q' x ab + rW q' x ev ab := by
    intro ab; unfold aW rW; ring
  have e2 : PhiW q' S (nx T x ev) - PhiW q' S x
      = ∑ ab ∈ S, aW q' x ab + ∑ ab ∈ S, rW q' x ev ab := by
    unfold PhiW
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ab _ => e ab
  unfold ZW
  rw [ck_nx hT ev]
  push_cast
  linarith

/-- Cauchy–Schwarz on the wedges hit by one tick. -/
theorem R_sq (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (hL : q * Fintype.card α ≤ 1)
    {T : ℕ} (x : St α T) (hT : ck x < T) (q' : ℝ) (h0 : 0 ≤ q') (h1 : q' ≤ 1)
    (S : Finset (α × α)) (hne : ∀ ab ∈ S, ab.1 ≠ ab.2) {h : ℕ} (hH : Hits 𝒯 S h)
    (ev : Ev α) (hev : pP 𝒯 w q x.1 ev ≠ 0) :
    (∑ ab ∈ S, rW q' x ev ab) ^ 2 ≤ h * ∑ ab ∈ S, rW q' x ev ab ^ 2 := by
  have hm := fun ab (hab : ab ∈ S) => wedge_mom hS q hq hL x hT q' h0 h1 ab (hne ab hab)
  have hsq0 : 0 ≤ ∑ ab ∈ S, rW q' x ev ab ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases pP_supp q x.1 ev hev with rfl | ⟨f, hf, -, rfl⟩
  · have : ∑ ab ∈ S, rW q' x none ab = 0 :=
      Finset.sum_eq_zero fun ab hab => (hm ab hab).2.1 none (by simp [ks]) (by simp [ks])
    rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · set F := S.filter (fun ab => ab.1 ∈ f ∨ ab.2 ∈ f) with hF
    have e1 : ∑ ab ∈ F, rW q' x (some (Sum.inl f)) ab = ∑ ab ∈ S, rW q' x (some (Sum.inl f)) ab := by
      rw [hF]
      refine Finset.sum_filter_of_ne fun ab hab hne0 => ?_
      by_contra hc
      push Not at hc
      exact hne0 ((hm ab hab).2.1 _ hc.1 hc.2)
    rw [← e1]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    have hc : ((F.card : ℕ) : ℝ) ≤ h := by exact_mod_cast hH f hf
    have hsub : ∑ ab ∈ F, rW q' x (some (Sum.inl f)) ab ^ 2
        ≤ ∑ ab ∈ S, rW q' x (some (Sum.inl f)) ab ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
    have h0' : 0 ≤ ∑ ab ∈ F, rW q' x (some (Sum.inl f)) ab ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (F.card : ℝ) * ∑ ab ∈ F, rW q' x (some (Sum.inl f)) ab ^ 2
        ≤ h * ∑ ab ∈ F, rW q' x (some (Sum.inl f)) ab ^ 2 :=
          mul_le_mul_of_nonneg_right hc h0'
      _ ≤ h * ∑ ab ∈ S, rW q' x (some (Sum.inl f)) ab ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)

omit [Fintype α] in
theorem cntR_eq_tt (S : Finset (α × α)) (L : Finset α) :
    cntR S L = ∑ ab ∈ S, (if ab.1 ∈ L ∧ ab.2 ∈ L then 0 else 1) := by
  unfold cntR
  refine Finset.sum_congr rfl fun ab _ => ?_
  by_cases h1 : ab.1 ∈ L <;> by_cases h2 : ab.2 ∈ L <;> simp [h1, h2]

/-- **One tick of a wedge family**.  Under the hazard
lower bound `q'` (from the degree stop) and the second stop rule `cntR S L ≤ Δ2`:
mean increment `≤ 0`; second moment `≤ 21 |S|² q² + h q (2 |S| u'² + |S| W + Δ2)`
(`u' = U (j+1)`, `h` the number of wedges a triangle can meet); increment `≤ 2 |S| q'`. -/
theorem wedge_step (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (hL : q * Fintype.card α ≤ 1)
    (hq1 : q ≤ 1) {T : ℕ} (x : St α T) (hT : ck x < T) (q' : ℝ) (h0 : 0 ≤ q') (hqq : q' ≤ q)
    (S : Finset (α × α)) (hne : ∀ ab ∈ S, ab.1 ≠ ab.2) {h : ℕ} (hH : Hits 𝒯 S h)
    (hhaz : ∀ g ∈ x.1, q' ≤ ∑ ev, pPS 𝒯 w q x ev * (if g ∈ ks ev then 1 else 0)) :
    ∑ ev, pPS 𝒯 w q x ev * (ZW q' S (nx T x ev) - ZW q' S x) ≤ 0 ∧
    (∀ Δ2 : ℝ, cntR S x.1 ≤ Δ2 →
      ∑ ev, pPS 𝒯 w q x ev * (ZW q' S (nx T x ev) - ZW q' S x) ^ 2
        ≤ 21 * (S.card : ℝ) ^ 2 * q ^ 2
          + h * q * (2 * S.card * U q' T (ck x + 1) ^ 2 + S.card * W + Δ2)) ∧
    ∀ ev, ZW q' S (nx T x ev) - ZW q' S x ≤ 2 * S.card * q' := by
  have h1 : q' ≤ 1 := hqq.trans hq1
  have hm := fun ab (hab : ab ∈ S) => wedge_mom hS q hq hL x hT q' h0 h1 ab (hne ab hab)
  set p := pPS 𝒯 w q x with hpd
  have hp0 : ∀ ev, 0 ≤ p ev := pP_nonneg hS q hq x.1 hL
  have hp1 : ∑ ev, p ev = 1 := pP_sum_one q x.1
  set s : ℝ := (S.card : ℝ) with hs
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  set A := ∑ ab ∈ S, aW q' x ab with hA
  have hAabs : |A| ≤ 2 * s * q' := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun ab hab => (hm ab hab).2.2.2.2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hs]; ring
  have hstep := fun ev => ZW_step q' S hT ev
  refine ⟨?_, fun Δ2 hΔ2 => ?_, fun ev => ?_⟩
  · -- the drift
    have hdr : ∀ ab ∈ S, scW q' x ab.1 * scW q' x ab.2 - q' ^ 2
        ≤ ∑ ev, p ev * (scW q' (nx T x ev) ab.1 * scW q' (nx T x ev) ab.2) :=
      fun ab _ => wedge_drift1 hS q hq hL x hT q' h0 h1 hhaz ab.1 ab.2
    have e : ∀ ev, ZW q' S (nx T x ev) - ZW q' S x
        = -PhiW q' S (nx T x ev) + (PhiW q' S x - s * q' ^ 2) := by
      intro ev; unfold ZW; rw [ck_nx hT ev]; push_cast; ring
    simp_rw [e]
    have e2 : ∑ ev, p ev * (-PhiW q' S (nx T x ev) + (PhiW q' S x - s * q' ^ 2))
        = -(∑ ab ∈ S, ∑ ev, p ev * (scW q' (nx T x ev) ab.1 * scW q' (nx T x ev) ab.2))
          + (PhiW q' S x - s * q' ^ 2) * ∑ ev, p ev := by
      unfold PhiW
      rw [Finset.sum_comm (s := S), Finset.mul_sum (s := Finset.univ), ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ev _ => ?_
      rw [mul_add, mul_neg, Finset.mul_sum]; ring
    rw [e2, hp1]
    have := Finset.sum_le_sum hdr
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    unfold PhiW
    rw [hs]; linarith
  · -- the variance
    set R : Ev α → ℝ := fun ev => ∑ ab ∈ S, rW q' x ev ab with hR
    set C := A + s * q' ^ 2 with hC
    have hz : ∀ ev, (ZW q' S (nx T x ev) - ZW q' S x) ^ 2 = C ^ 2 + 2 * C * R ev + 1 * R ev ^ 2 := by
      intro ev; rw [hstep ev]; ring
    simp_rw [hz]
    rw [sum_lin3, hp1]
    have hER : ∑ ev, p ev * R ev ≤ 2 * q * s := by
      simp only [hR, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun ab hab => (hm ab hab).2.2.1).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, hs]; ring
    have hER0 : 0 ≤ ∑ ev, p ev * R ev := Finset.sum_nonneg fun ev _ =>
      mul_nonneg (hp0 ev) (Finset.sum_nonneg fun ab hab => (hm ab hab).1 ev)
    have hER2 : ∑ ev, p ev * R ev ^ 2
        ≤ h * q * (2 * s * U q' T (ck x + 1) ^ 2 + s * W + Δ2) := by
      have hpt : ∀ ev, p ev * R ev ^ 2 ≤ h * (∑ ab ∈ S, p ev * rW q' x ev ab ^ 2) := by
        intro ev
        rw [← Finset.mul_sum]
        by_cases hpe : p ev = 0
        · rw [hpe]; simp
        · have := R_sq hS q hq hL x hT q' h0 h1 S hne hH ev hpe
          have := mul_le_mul_of_nonneg_left this (hp0 ev)
          simp only [hR]; nlinarith
      refine (Finset.sum_le_sum fun ev _ => hpt ev).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum : ∑ ab ∈ S, ∑ ev, p ev * rW q' x ev ab ^ 2
          ≤ ∑ ab ∈ S, (2 * q * U q' T (ck x + 1) ^ 2 + q * W
            + q * (if ab.1 ∈ x.1 ∧ ab.2 ∈ x.1 then 0 else 1)) :=
        Finset.sum_le_sum fun ab hab => (hm ab hab).2.2.2.1
      have hcl : ∑ ab ∈ S, (2 * q * U q' T (ck x + 1) ^ 2 + q * W
            + q * (if ab.1 ∈ x.1 ∧ ab.2 ∈ x.1 then 0 else 1))
          = s * (2 * q * U q' T (ck x + 1) ^ 2 + q * W) + q * cntR S x.1 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, cntR_eq_tt, Finset.mul_sum]
      rw [hcl] at hsum
      have hq0 : 0 ≤ q * cntR S x.1 := mul_nonneg hq (cntR_nonneg S x.1)
      have : q * cntR S x.1 ≤ q * Δ2 := mul_le_mul_of_nonneg_left hΔ2 hq
      have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hsum hh0
      nlinarith
    have hCabs : |C| ≤ 3 * s * q := by
      refine (abs_add_le _ _).trans ?_
      have hq'2 : q' ^ 2 ≤ q := by nlinarith
      rw [abs_of_nonneg (by positivity : 0 ≤ s * q' ^ 2)]
      nlinarith
    have h2C : 2 * C * ∑ ev, p ev * R ev ≤ 2 * (3 * s * q) * (2 * q * s) := by
      have := neg_abs_le C
      have : C * ∑ ev, p ev * R ev ≤ |C| * ∑ ev, p ev * R ev :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hER0
      have : |C| * ∑ ev, p ev * R ev ≤ (3 * s * q) * (2 * q * s) :=
        mul_le_mul hCabs hER hER0 (by positivity)
      linarith
    have hC2 : C ^ 2 ≤ (3 * s * q) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hCabs 2
    nlinarith
  · -- the increment
    rw [hstep ev]
    have : 0 ≤ ∑ ab ∈ S, rW q' x ev ab := Finset.sum_nonneg fun ab hab => (hm ab hab).1 ev
    have := neg_abs_le A
    have : 0 ≤ s * q' ^ 2 := by positivity
    linarith

end Dist

/-! ## The combined Freedman bound -/

section Comb
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {W : ℝ}

theorem PhiW_T (q' : ℝ) (S : Finset (α × α)) {T : ℕ} (x : St α T) (hx : ck x = T) :
    PhiW q' S x = ((S.filter (fun ab => ab.1 ∉ x.1 ∧ ab.2 ∉ x.1)).card : ℝ) := by
  unfold PhiW scW
  rw [hx, U_T, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun ab _ => ?_
  by_cases h1 : ab.1 ∈ x.1 <;> by_cases h2 : ab.2 ∈ x.1 <;> simp [h1, h2]

theorem PhiW_x0 (q' : ℝ) (S : Finset (α × α)) (T : ℕ) :
    PhiW q' S (x0 α T) = (S.card : ℝ) * U q' T 0 ^ 2 := by
  unfold PhiW scW
  have : ck (x0 α T) = 0 := rfl
  simp only [this, show (x0 α T).1 = Finset.univ from rfl, Finset.mem_univ, if_true]
  rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The per-tick variance bound of a wedge family (`|S| ≤ sD`, `u' ≤ U₀`). -/
noncomputable def vW (q q' W : ℝ) (T hw : ℕ) (sD Δ2 : ℝ) : ℝ :=
  21 * sD ^ 2 * q ^ 2 + hw * q * (2 * sD * U q' T 0 ^ 2 + sD * W + Δ2)

/-- The wedge exponent: `θ λ - bk(2 θ sD q) θ² T vW`. -/
noncomputable def XW (q q' W : ℝ) (T hw : ℕ) (sD Δ2 θw lw : ℝ) : ℝ :=
  θw * lw - bk (θw * (2 * sD * q)) * θw ^ 2 * (T * vW q q' W T hw sD Δ2)

/-- All counters below their thresholds, and at the final clock every wedge family has at least
`|S| U₀² - |S| q'² T - λ` wedges with both edges dead. -/
def WGood {ρ κ : Type*} (I : ρ → Finset (α × α)) (Δc : ρ → ℝ) (q' : ℝ)
    (S : κ → Finset (α × α)) (lw : ℝ) {T : ℕ} (x : St α T) : Prop :=
  CGood I Δc x ∧ (ck x = T → ∀ k, ((S k).card : ℝ) * U q' T 0 ^ 2
    - (S k).card * q' ^ 2 * T - lw ≤ PhiW q' (S k) x)

set_option maxHeartbeats 2000000 in
/-- **The combined Freedman bound (H2 + H3).**  Counters as in `pr_cnt`; among them the star
counters `dv v` (`I (dv v) = diag (N v)`, threshold `≤ Δ`: the degree stop R1) and the wedge
counters `wk k` (`I (wk k) = S k`, threshold `≤ Δ2`: the stop rule R2).  The wedge families
`S k` consist of pairs of distinct edges, every triangle meets at most `hw` wedges of a family,
`|S k| ≤ sD`, and `q' ≤ q (1 - 2 Δ W)`.  Then the probability that at time `T` some counter
exceeds its threshold or some wedge family has fewer than `|S| U₀² - |S| q'² T - lw` dead wedges is
at most `(T + 1) ∑_r exp (-Xc ..) + ∑_k exp (-XW ..)`. -/
theorem pr_wedge (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hL : q * Fintype.card α ≤ 1) (T : ℕ)
    {ρ : Type*} [Fintype ρ] (I : ρ → Finset (α × α)) (h : ρ → ℕ) (c Δc θ : ρ → ℝ)
    (hH : ∀ r, Hits 𝒯 (I r) (h r)) (hc : ∀ r, q * ∑ ab ∈ I r, wt ab ≤ c r)
    (hθ : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r * h r ≤ 1)
    (Δ : ℝ) (dv : ι → ρ) (hdv : ∀ v, I (dv v) = diag (N v)) (hΔdv : ∀ v, Δc (dv v) ≤ Δ)
    (q' : ℝ) (hq'0 : 0 ≤ q') (hq'q : q' ≤ q) (hq'Δ : q' ≤ q * (1 - 2 * Δ * W))
    {κ : Type*} [Fintype κ] (S : κ → Finset (α × α)) (hne : ∀ k, ∀ ab ∈ S k, ab.1 ≠ ab.2)
    (hw : ℕ) (hHw : ∀ k, Hits 𝒯 (S k) hw) (sD : ℝ) (hsD0' : 0 ≤ sD) (hsD : ∀ k, ((S k).card : ℝ) ≤ sD)
    (Δ2 : ℝ) (wk : κ → ρ) (hwk : ∀ k, I (wk k) = S k) (hΔwk : ∀ k, Δc (wk k) ≤ Δ2)
    (hΔ2 : 0 ≤ Δ2) (θw lw : ℝ) (hθw : 0 ≤ θw) (hθw1 : θw * (2 * sD * q) ≤ 1) :
    Pr (KE 𝒯 w q T) T (x0 α T) (fun y => ¬ WGood I Δc q' S lw y) ≤
      ((T : ℝ) + 1) * ∑ r, Real.exp (-Xc T (h r) (c r) (Δc r) (θ r))
        + (Fintype.card κ : ℝ) * Real.exp (-XW q q' W T hw sD Δ2 θw lw) := by
  classical
  have hK := KE_isKernel hS q hq T hL
  have hc0 : ∀ r, 0 ≤ c r := fun r =>
    le_trans (mul_nonneg hq (Finset.sum_nonneg fun ab _ => wt_nonneg ab)) (hc r)
  have hjT : ∀ j : Fin (T + 1), j.val ≤ T := fun j => Nat.lt_succ_iff.mp j.isLt
  have hq'1 : q' ≤ 1 := hq'q.trans hq1
  have hsD0 : ∀ _k : κ, 0 ≤ sD := fun _ => hsD0'
  have hW0 := hS.W0
  have hU0 := U_nonneg (T := T) hq'0 hq'1 0
  -- `vW` dominates the per-tick variance of every family
  have hvW : ∀ k (x : St α T), ck x < T → cntR (S k) x.1 ≤ Δ2 →
      21 * ((S k).card : ℝ) ^ 2 * q ^ 2
        + hw * q * (2 * (S k).card * U q' T (ck x + 1) ^ 2 + (S k).card * W + Δ2)
      ≤ vW q q' W T hw sD Δ2 := by
    intro k x _ _
    unfold vW
    have hs := hsD k
    have hs0 : (0 : ℝ) ≤ (S k).card := Nat.cast_nonneg _
    have hu : U q' T (ck x + 1) ^ 2 ≤ U q' T 0 ^ 2 :=
      pow_le_pow_left₀ (U_nonneg hq'0 hq'1 _) (U_anti hq'0 hq'1 (Nat.zero_le _)) 2
    have h1 : ((S k).card : ℝ) ^ 2 ≤ sD ^ 2 := pow_le_pow_left₀ hs0 hs 2
    have h2 : 2 * ((S k).card : ℝ) * U q' T (ck x + 1) ^ 2 + (S k).card * W
        ≤ 2 * sD * U q' T 0 ^ 2 + sD * W := by
      have := mul_le_mul hs hu (sq_nonneg _) (hsD0 k)
      nlinarith [mul_le_mul_of_nonneg_right hs hW0]
    have hhq : (0 : ℝ) ≤ hw * q := mul_nonneg (Nat.cast_nonneg _) hq
    nlinarith [mul_le_mul_of_nonneg_left h2 hhq, mul_le_mul_of_nonneg_right h1 (sq_nonneg q)]
  have hvW0 : 0 ≤ vW q q' W T hw sD Δ2 := by
    unfold vW
    positivity
  set ZJ : (ρ × Fin (T + 1)) ⊕ κ → St α T → ℝ := fun k => match k with
    | Sum.inl rj => Zc (I rj.1) (c rj.1)
    | Sum.inr k => ZW q' (S k) with hZJ
  set θJ : (ρ × Fin (T + 1)) ⊕ κ → ℝ := fun k => match k with
    | Sum.inl rj => θ rj.1
    | Sum.inr _ => θw with hθJ
  set cJ : (ρ × Fin (T + 1)) ⊕ κ → ℝ := fun k => match k with
    | Sum.inl rj => Δc rj.1 - c rj.1 * rj.2.val
    | Sum.inr k => -(((S k).card : ℝ) * U q' T 0 ^ 2) + lw with hcJ
  set bJ : (ρ × Fin (T + 1)) ⊕ κ → ℝ := fun k => match k with
    | Sum.inl rj => θ rj.1 * h rj.1
    | Sum.inr _ => θw * (2 * sD * q) with hbJ
  set vJ : (ρ × Fin (T + 1)) ⊕ κ → ℕ → ℝ := fun k _ => match k with
    | Sum.inl rj => (h rj.1 : ℝ) * c rj.1 + c rj.1 ^ 2
    | Sum.inr _ => vW q q' W T hw sD Δ2 with hvJ
  set HJ : (ρ × Fin (T + 1)) ⊕ κ → ℕ := fun k => match k with
    | Sum.inl rj => rj.2.val
    | Sum.inr _ => T with hHJ
  -- consequences of `WGood` at a running state
  have hgood : ∀ x : St α T, WGood I Δc q' S lw x → ck x < T →
      (∀ g ∈ x.1, q' ≤ ∑ ev, pPS 𝒯 w q x ev * (if g ∈ ks ev then 1 else 0)) ∧
      (∀ k, cntR (S k) x.1 ≤ Δ2) := by
    intro x hx _
    have hD : DegG N Δ x := by
      intro v
      have := hx.1 (dv v)
      rw [hdv v, cntR_diag] at this
      exact this.trans (hΔdv v)
    refine ⟨fun g hg => hq'Δ.trans (hazard_ge_state hS q hq Δ hD hg), fun k => ?_⟩
    have := hx.1 (wk k)
    rw [hwk k] at this
    exact this.trans (hΔwk k)
  refine le_trans (stopped_freedman hK (fun _ => True) (WGood I Δc q' S lw) ck T
    (Finset.univ : Finset ((ρ × Fin (T + 1)) ⊕ κ)) HJ ZJ θJ cJ bJ vJ
    (fun _ _ _ _ => trivial) ?hsize ?hθ ?hv ?hb0 ?hb1 ?hmean ?hvar ?hb ?hbad
    (fun y => ¬ WGood I Δc q' S lw y) T le_rfl (fun y _ h => Or.inl h) T (x0 α T) trivial
    (by show 0 + T = T; simp)) ?_
  case hsize =>
    intro x y _ _ hT hpos
    obtain ⟨ev, -, rfl⟩ := KE_pos q x y hpos
    exact ck_nx hT ev
  case hθ =>
    rintro (k | k) _
    · exact hθ k.1
    · exact hθw
  case hv =>
    rintro (k | k) _ _
    · show 0 ≤ (h k.1 : ℝ) * c k.1 + c k.1 ^ 2
      have := hc0 k.1; positivity
    · exact hvW0
  case hb0 =>
    rintro (k | k) _
    · exact mul_nonneg (hθ k.1) (Nat.cast_nonneg _)
    · show 0 ≤ θw * (2 * sD * q)
      positivity
  case hb1 =>
    rintro (k | k) _
    · exact hθ1 k.1
    · exact hθw1
  case hmean =>
    rintro (k | k) _ x _ hG hT _
    · rw [KE_sum]
      exact (cnt_step hS q hq hL (hH k.1) (hc k.1) x hT).1
    · rw [KE_sum]
      obtain ⟨hhaz, -⟩ := hgood x hG hT
      exact (wedge_step hS q hq hL hq1 x hT q' hq'0 hq'q (S k) (hne k) (hHw k) hhaz).1
  case hvar =>
    rintro (k | k) _ x _ hG hT _
    · rw [KE_sum]
      exact (cnt_step hS q hq hL (hH k.1) (hc k.1) x hT).2.1
    · rw [KE_sum]
      obtain ⟨hhaz, h2⟩ := hgood x hG hT
      exact ((wedge_step hS q hq hL hq1 x hT q' hq'0 hq'q (S k) (hne k) (hHw k) hhaz).2.1
        Δ2 (h2 k)).trans (hvW k x hT (h2 k))
  case hb =>
    rintro (k | k) _ x y _ hG hT _ hpos
    · obtain ⟨ev, hev, rfl⟩ := KE_pos q x y hpos
      have := (cnt_step hS q hq hL (hH k.1) (hc k.1) x hT).2.2 ev hev
      exact mul_le_mul_of_nonneg_left this (hθ k.1)
    · obtain ⟨ev, -, rfl⟩ := KE_pos q x y hpos
      obtain ⟨hhaz, -⟩ := hgood x hG hT
      have h3 := (wedge_step hS q hq hL hq1 x hT q' hq'0 hq'q (S k) (hne k) (hHw k) hhaz).2.2 ev
      show θw * (ZW q' (S k) (nx T x ev) - ZW q' (S k) x) ≤ θw * (2 * sD * q)
      refine mul_le_mul_of_nonneg_left (h3.trans ?_) hθw
      have := hsD k
      have : (0 : ℝ) ≤ (S k).card := Nat.cast_nonneg _
      have := mul_le_mul (hsD k) hq'q hq'0 hsD0'
      nlinarith
  case hbad =>
    intro y _ hy hyT
    unfold WGood at hy
    rw [not_and_or] at hy
    rcases hy with hy | hy
    · unfold CGood at hy
      push Not at hy
      obtain ⟨r, hr⟩ := hy
      refine ⟨Sum.inl (r, ⟨ck y, by unfold ck; exact y.2.2.2.isLt⟩), Finset.mem_univ _, rfl, ?_⟩
      show Δc r - c r * (ck y : ℝ) ≤ cntR (I r) y.1 - c r * (ck y : ℝ)
      linarith
    · rw [Classical.not_imp] at hy
      obtain ⟨hyT', hk⟩ := hy
      push Not at hk
      obtain ⟨k, hk⟩ := hk
      refine ⟨Sum.inr k, Finset.mem_univ _, hyT'.symm, ?_⟩
      show -(((S k).card : ℝ) * U q' T 0 ^ 2) + lw ≤ ZW q' (S k) y
      unfold ZW
      rw [hyT']
      linarith
  have hZ0 : ∀ k, ZW q' (S k) (x0 α T) = -(((S k).card : ℝ) * U q' T 0 ^ 2) := by
    intro k
    unfold ZW
    rw [PhiW_x0]; simp [ck, x0]
  have hZc0 : ∀ r, Zc (I r) (c r) (x0 α T) = 0 := by
    intro r
    unfold Zc
    rw [show (x0 α T).1 = Finset.univ from rfl, cntR_univ]
    simp [ck, x0]
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · calc ∑ k : ρ × Fin (T + 1), Real.exp (-θJ (Sum.inl k) * (cJ (Sum.inl k) - ZJ (Sum.inl k) (x0 α T))
          + bk (bJ (Sum.inl k)) * θJ (Sum.inl k) ^ 2
            * ∑ i ∈ Finset.Ico (ck (x0 α T)) (HJ (Sum.inl k)), vJ (Sum.inl k) i)
        ≤ ∑ k : ρ × Fin (T + 1), Real.exp (-Xc T (h k.1) (c k.1) (Δc k.1) (θ k.1)) := by
          refine Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr ?_
          show -θ k.1 * ((Δc k.1 - c k.1 * k.2.val) - Zc (I k.1) (c k.1) (x0 α T))
            + bk (θ k.1 * h k.1) * θ k.1 ^ 2
              * ∑ i ∈ Finset.Ico (ck (x0 α T)) k.2.val, ((h k.1 : ℝ) * c k.1 + c k.1 ^ 2) ≤ _
          rw [hZc0 k.1, show ck (x0 α T) = 0 from rfl]
          exact cnt_exp_le T (h k.1) (c k.1) (Δc k.1) (θ k.1) (hc0 k.1) (hθ k.1) (hθ1 k.1)
            k.2.val (hjT k.2)
      _ = ((T : ℝ) + 1) * ∑ r, Real.exp (-Xc T (h r) (c r) (Δc r) (θ r)) := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          push_cast; ring
  · refine le_of_eq ?_
    calc ∑ k : κ, Real.exp (-θJ (Sum.inr k) * (cJ (Sum.inr k) - ZJ (Sum.inr k) (x0 α T))
          + bk (bJ (Sum.inr k)) * θJ (Sum.inr k) ^ 2
            * ∑ i ∈ Finset.Ico (ck (x0 α T)) (HJ (Sum.inr k)), vJ (Sum.inr k) i)
        = ∑ k : κ, Real.exp (-XW q q' W T hw sD Δ2 θw lw) := by
          refine Finset.sum_congr rfl fun k _ => congrArg Real.exp ?_
          show -θw * ((-(((S k).card : ℝ) * U q' T 0 ^ 2) + lw) - ZW q' (S k) (x0 α T))
            + bk (θw * (2 * sD * q)) * θw ^ 2
              * ∑ i ∈ Finset.Ico (ck (x0 α T)) T, vW q q' W T hw sD Δ2 = _
          rw [hZ0 k, show ck (x0 α T) = 0 from rfl, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul, Nat.sub_zero]
          unfold XW; ring
      _ = (Fintype.card κ : ℝ) * Real.exp (-XW q q' W T hw sD Δ2 θw lw) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The preliminary packing of the packing reserve (H2 + H3).**  If the failure bound of `pr_wedge` is
`< 1`, some state `y` at time `T` reachable by the packing chain satisfies the invariant
(`y.2.2.1 ⊆ 𝒯` edge-disjoint, `y.1 = univ \ ⋃ y.2.2.1`), every counter is below its threshold,
and every wedge family `S k` has at least `|S k| (U₀² - q'² T) - lw` wedges with both edges
packed. -/
theorem prelim_wedge (hS : PSys 𝒯 w N W) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hL : q * Fintype.card α ≤ 1) (T : ℕ)
    {ρ : Type*} [Fintype ρ] (I : ρ → Finset (α × α)) (h : ρ → ℕ) (c Δc θ : ρ → ℝ)
    (hH : ∀ r, Hits 𝒯 (I r) (h r)) (hc : ∀ r, q * ∑ ab ∈ I r, wt ab ≤ c r)
    (hθ : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r * h r ≤ 1)
    (Δ : ℝ) (dv : ι → ρ) (hdv : ∀ v, I (dv v) = diag (N v)) (hΔdv : ∀ v, Δc (dv v) ≤ Δ)
    (q' : ℝ) (hq'0 : 0 ≤ q') (hq'q : q' ≤ q) (hq'Δ : q' ≤ q * (1 - 2 * Δ * W))
    {κ : Type*} [Fintype κ] (S : κ → Finset (α × α)) (hne : ∀ k, ∀ ab ∈ S k, ab.1 ≠ ab.2)
    (hw : ℕ) (hHw : ∀ k, Hits 𝒯 (S k) hw) (sD : ℝ) (hsD0' : 0 ≤ sD)
    (hsD : ∀ k, ((S k).card : ℝ) ≤ sD)
    (Δ2 : ℝ) (wk : κ → ρ) (hwk : ∀ k, I (wk k) = S k) (hΔwk : ∀ k, Δc (wk k) ≤ Δ2)
    (hΔ2 : 0 ≤ Δ2) (θw lw : ℝ) (hθw : 0 ≤ θw) (hθw1 : θw * (2 * sD * q) ≤ 1)
    (hfail : ((T : ℝ) + 1) * ∑ r, Real.exp (-Xc T (h r) (c r) (Δc r) (θ r))
        + (Fintype.card κ : ℝ) * Real.exp (-XW q q' W T hw sD Δ2 θw lw) < 1) :
    ∃ y : St α T, Reach (KE 𝒯 w q T) T (x0 α T) y ∧ InvP 𝒯 y ∧ ck y = T ∧ CGood I Δc y ∧
      ∀ k, ((S k).card : ℝ) * (U q' T 0 ^ 2 - q' ^ 2 * T) - lw
        ≤ ((S k).filter (fun ab => ab.1 ∉ y.1 ∧ ab.2 ∉ y.1)).card := by
  have hK := KE_isKernel hS q hq T hL
  obtain ⟨y, hr, hy⟩ := exists_reach hK _ T (x0 α T)
    (lt_of_le_of_lt (pr_wedge hS q hq hq1 hL T I h c Δc θ hH hc hθ hθ1 Δ dv hdv hΔdv q' hq'0
      hq'q hq'Δ S hne hw hHw sD hsD0' hsD Δ2 wk hwk hΔwk hΔ2 θw lw hθw hθw1) hfail)
  obtain ⟨hI, hck⟩ := reach_KE q T (invP_x0 T) (by simp [ck, x0]) hr
  have hck' : ck y = T := by rw [hck]; simp [ck, x0]
  have hG := not_not.mp hy
  refine ⟨y, hr, hI, hck', hG.1, fun k => ?_⟩
  have := hG.2 hck' k
  rw [PhiW_T q' (S k) y hck'] at this
  linarith

end Comb

end OverfullExplicit.Palette.T10H
