import OverfullExplicit.Palette.T9G
import OverfullExplicit.Palette.T9Win

/-!
# T9WinG: the `λ`-window potential

For a window `M` (meeting every triangle in at most two edges), with `Y` its live and `W` its
discarded edges, the stopped process

  `Φ = λ^W · √(1 + r_i)^Y`,  `r_i = min(λ² - 1, U_i)`,
  `U_i = (s_T (λ² - 1) + 4 λ (λ - 1) q a (T - i)) / s_i`

is a supermartingale (`phiG_super`), provided `4 λ (λ - 1) a ≤ (λ² - 1) s_T`.  At time `T`,
`Φ = λ^(W + Y)`; at time `0`, `Φ = (1 + r_0)^(|M|/2)` with
`r_0 ≤ s_T (λ² - 1) + 4 λ (λ - 1) a q T`.  The window packings take `λ = e^{1/100}`
(the `e^{.01}` potential); `T9Win` is the case `λ = √2` with `r_T = 1`.

`eq_core_winG`: `eq_coreG` together with the window bounds.
-/

namespace OverfullExplicit.Palette.T9G

open Finset OverfullExplicit.Palette.T9 OverfullExplicit.Palette.T9Eq
open OverfullExplicit.Palette.Freedman

/-! ## Algebra -/

section AlgG

/-- the per-event bound with a general discard factor `λ ≥ 1` -/
lemma ev_boundG (β lam : ℝ) (hβ : 1 ≤ β) (hlam : 1 ≤ lam) (Y k d : ℕ) (hk : k ≤ Y)
    (hkd : (d = 0 ∧ k ≤ 2) ∨ (d = 1 ∧ k = 1)) :
    lam ^ d * β ^ (Y - k) ≤
      β ^ Y * (1 - k * (β ^ 2 - 1) / (2 * β ^ 2) + d * (lam - 1) / β) := by
  have hβ0 : 0 < β := by linarith
  have hY : β ^ Y = β ^ (Y - k) * β ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hY]
  set P := β ^ (Y - k) with hP
  have hP0 : 0 < P := by positivity
  rcases hkd with ⟨rfl, hk2⟩ | ⟨rfl, rfl⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp only [pow_zero, one_mul, pow_one, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div,
        add_zero]
      have : 1 ≤ β * (1 - 1 * (β ^ 2 - 1) / (2 * β ^ 2)) := by
        rw [show β * (1 - 1 * (β ^ 2 - 1) / (2 * β ^ 2)) = (β ^ 2 + 1) / (2 * β) by
          field_simp; ring]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (β - 1)]
      have h2 := mul_le_mul_of_nonneg_left this hP0.le
      linarith [show P * (β * (1 - 1 * (β ^ 2 - 1) / (2 * β ^ 2))) =
        P * β * (1 - (β ^ 2 - 1) / (2 * β ^ 2)) by ring]
    · simp only [pow_zero, one_mul, Nat.cast_ofNat, Nat.cast_zero, zero_mul, zero_div, add_zero]
      have : β ^ 2 * (1 - 2 * (β ^ 2 - 1) / (2 * β ^ 2)) = 1 := by field_simp; ring
      nlinarith
  · simp only [pow_one, Nat.cast_one, one_mul]
    have h1 : lam ≤ β * (1 - (β ^ 2 - 1) / (2 * β ^ 2) + (lam - 1) / β) := by
      rw [show β * (1 - (β ^ 2 - 1) / (2 * β ^ 2) + (lam - 1) / β) =
          (β ^ 2 + 1) / (2 * β) + (lam - 1) by field_simp; ring]
      have : 1 ≤ (β ^ 2 + 1) / (2 * β) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (β - 1)]
      linarith
    nlinarith

/-- the case `Y = 1` (concavity of the square root), general `λ` -/
lemma y1_boundG (β lam κ q : ℝ) (hβ : 1 ≤ β) (hlam : 1 ≤ lam) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 - q) * β + q * (1 + (lam - 1) * κ) ≤
      Real.sqrt ((1 - q) * β ^ 2 + q * (1 + 2 * lam * (lam - 1) * κ)) := by
  have hl0 : 0 ≤ lam - 1 := by linarith
  set Bv := Real.sqrt (1 + 2 * lam * (lam - 1) * κ) with hBv
  have hin : 0 ≤ 1 + 2 * lam * (lam - 1) * κ := by
    have : 0 ≤ 2 * lam * (lam - 1) * κ := by
      have : 0 ≤ lam := by linarith
      positivity
    linarith
  have hBv2 : Bv ^ 2 = 1 + 2 * lam * (lam - 1) * κ := Real.sq_sqrt hin
  have hBv0 : 0 ≤ Bv := Real.sqrt_nonneg _
  have h1 : 1 + (lam - 1) * κ ≤ Bv := by
    rw [hBv, Real.le_sqrt (by positivity) hin]
    have : (lam - 1) ^ 2 * κ * (2 - κ) ≥ 0 := by
      have : 0 ≤ 2 - κ := by linarith
      positivity
    nlinarith
  have h2 : (1 - q) * β + q * (1 + (lam - 1) * κ) ≤ (1 - q) * β + q * Bv := by
    nlinarith
  refine h2.trans ?_
  rw [Real.le_sqrt (by nlinarith) (by nlinarith)]
  rw [← hBv2]
  nlinarith [mul_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hq1)) (sq_nonneg (β - Bv))]

end AlgG

/-! ## The potential -/

section WinCoreG
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {m q a : ℝ} {T : ℕ}

/-- `U_i = (s_T (λ² - 1) + 4 λ (λ - 1) q a (T - i)) / s_i` -/
noncomputable def UG (q a lam : ℝ) (T i : ℕ) : ℝ :=
  (sq q T * (lam ^ 2 - 1) + 4 * lam * (lam - 1) * q * a * ((T : ℝ) - i)) / sq q i

/-- `r_i = min (λ² - 1) U_i` -/
noncomputable def rrG (q a lam : ℝ) (T i : ℕ) : ℝ := min (lam ^ 2 - 1) (UG q a lam T i)

/-- the window potential `λ^W · √(1 + r_i)^Y` -/
noncomputable def PhiG (M : Finset α) (q a lam : ℝ) (T : ℕ) (x : St α T) : ℝ :=
  lam ^ (M ∩ x.2.1).card * Real.sqrt (1 + rrG q a lam T (ck x)) ^ (M ∩ x.1).card

lemma UG_rec (hq0 : 0 ≤ q) (hq1 : q < 1) (lam : ℝ) (i : ℕ) :
    UG q a lam T i = (1 - q) * UG q a lam T (i + 1) + 4 * lam * (lam - 1) * q * a / sq q i := by
  have h0 := sq_pos' hq0 hq1 i
  have h1q : (1 - q) ≠ 0 := by linarith
  unfold UG
  rw [sq_succ]
  field_simp
  push_cast
  ring

lemma rrG_T (hq0 : 0 ≤ q) (hq1 : q < 1) (lam : ℝ) : rrG q a lam T T = lam ^ 2 - 1 := by
  have h0 := sq_pos' hq0 hq1 T
  unfold rrG UG
  rw [sub_self, mul_zero, add_zero, mul_div_cancel_left₀ _ h0.ne', min_self]

lemma rrG_nonneg (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a) {lam : ℝ} (hlam : 1 ≤ lam) {i : ℕ}
    (hi : i ≤ T) : 0 ≤ rrG q a lam T i := by
  have h0 := sq_pos' hq0 hq1 i
  have h1 := sq_pos' hq0 hq1 T
  have : (0 : ℝ) ≤ (T : ℝ) - i := by
    have : (i : ℝ) ≤ T := by exact_mod_cast hi
    linarith
  have hl : 0 ≤ lam ^ 2 - 1 := by nlinarith
  have hl1 : 0 ≤ lam - 1 := by linarith
  unfold rrG UG
  apply le_min hl
  have : 0 ≤ 4 * lam * (lam - 1) * q * a * ((T : ℝ) - i) := by
    have : 0 ≤ lam := by linarith
    positivity
  positivity

lemma rrG_le (lam : ℝ) (i : ℕ) : rrG q a lam T i ≤ lam ^ 2 - 1 := min_le_left _ _

/-- The recursion inequality `r_i ≥ (1 - q) r_{i+1} + 4 λ (λ - 1) q a / s_i`. -/
lemma rrG_rec (hq0 : 0 ≤ q) (hq1 : q < 1) {lam : ℝ} (hlam : 1 ≤ lam) {i : ℕ} (hi : i < T)
    (hcap : 4 * lam * (lam - 1) * a ≤ (lam ^ 2 - 1) * sq q T) :
    (1 - q) * rrG q a lam T (i + 1) + 4 * lam * (lam - 1) * q * a / sq q i
      ≤ rrG q a lam T i := by
  have hs0 := sq_pos' hq0 hq1 i
  have hsT : sq q T ≤ sq q i :=
    pow_le_pow_of_le_one (by linarith : (0:ℝ) ≤ 1 - q) (by linarith) hi.le
  have hl : 0 ≤ lam ^ 2 - 1 := by nlinarith
  have h1q : 0 ≤ 1 - q := by linarith
  unfold rrG
  apply le_min
  · have h1 : (1 - q) * min (lam ^ 2 - 1) (UG q a lam T (i + 1)) ≤ (1 - q) * (lam ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) h1q
    have h2 : 4 * lam * (lam - 1) * q * a / sq q i ≤ q * (lam ^ 2 - 1) := by
      rw [div_le_iff₀ hs0]
      have : (lam ^ 2 - 1) * sq q T ≤ (lam ^ 2 - 1) * sq q i := mul_le_mul_of_nonneg_left hsT hl
      nlinarith
    linarith
  · rw [UG_rec hq0 hq1 lam i]
    have : (1 - q) * min (lam ^ 2 - 1) (UG q a lam T (i + 1)) ≤ (1 - q) * UG q a lam T (i + 1) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) h1q
    linarith

set_option maxHeartbeats 2000000 in
/-- **The `λ`-window potential is a supermartingale** at good states before time `T`. -/
theorem phiG_step (hS : Sys 𝒯 w N m) (hP : Par m q a T) (M : Finset α)
    (hM2 : ∀ f ∈ 𝒯, (f ∩ M).card ≤ 2) {lam : ℝ} (hlam : 1 ≤ lam)
    (hcap : 4 * lam * (lam - 1) * a ≤ (lam ^ 2 - 1) * sq q T)
    (x : St α T) (hG : GoodS 𝒯 w N m q a T x) (hT : ck x < T) :
    ∑ ev, pS 𝒯 w q a T x ev * PhiG M q a lam T (nx T x ev) ≤ PhiG M q a lam T x := by
  have hm := hS.hm
  have hm0 : 0 < m := by linarith
  obtain ⟨hq0, hq16, -⟩ := par_q hm hP
  obtain ⟨hs0, hs1, has, -, -, ha1, -⟩ := par_at hm hP hT.le
  have ha0 := hP.ha0
  have hq1 : q < 1 := by linarith
  obtain ⟨hos, -, -, -⟩ := good_step hS hP x hG hT
  set i := ck x with hi
  set s := sq q i with hs
  set den := s ^ 2 + a * s with hden
  set p := pS 𝒯 w q a T x with hpdef
  set L := x.1 with hL
  set Y := (M ∩ L).card with hY
  set W := (M ∩ x.2.1).card with hW
  set ρ := rrG q a lam T (i + 1) with hρ
  set r := rrG q a lam T i with hr
  set κ := 2 * a / s with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hκ2 : κ ≤ 2 := by rw [hκdef, div_le_iff₀ hs0]; linarith
  have hρ0 : 0 ≤ ρ := rrG_nonneg hq0.le hq1 ha0.le hlam (by omega)
  have hρ1 : ρ ≤ lam ^ 2 - 1 := rrG_le lam (i + 1)
  have hrec : (1 - q) * ρ + q * (2 * lam * (lam - 1) * κ) ≤ r := by
    have := rrG_rec hq0.le hq1 hlam hT hcap
    rw [← hρ, ← hr, ← hs] at this
    have e : q * (2 * lam * (lam - 1) * κ) = 4 * lam * (lam - 1) * q * a / s := by
      rw [hκdef]; field_simp; ring
    linarith
  set β := Real.sqrt (1 + ρ) with hβ
  have hβ2 : β ^ 2 = 1 + ρ := Real.sq_sqrt (by linarith)
  have hβ1 : 1 ≤ β := by rw [hβ, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hβ0 : 0 < β := by linarith
  have hβl : β ≤ lam := by
    rw [hβ, Real.sqrt_le_left (by linarith)]; linarith
  have hl1 : 0 ≤ lam - 1 := by linarith
  -- facts on events
  have hpn : ∀ ev, 0 ≤ p ev := hos.nonneg
  have hp1 : ∑ ev, p ev = 1 := hos.sum_one
  have hEK : ∑ ev, p ev * ((ks ev ∩ M).card : ℝ) = q * Y := EK_win hos M
  have hED : ∑ ev, p ev * ((dk ev ∩ M).card : ℝ) ≤ q * κ * Y := by
    have hA : ∀ e, Aw 𝒯 w L e ≤ den := fun e => by
      have := (abs_le.mp (hG.1 e)).2; rw [hden]; linarith
    have hAl : ∀ e, s ^ 2 - a * s ≤ Aw 𝒯 w L e := fun e => by
      have := (abs_le.mp (hG.1 e)).1; linarith
    have hden0 : 0 < den := by positivity
    have hκ' : ∀ e ∈ L, 0 ≤ 1 - Aw 𝒯 w L e / den ∧ 1 - Aw 𝒯 w L e / den ≤ 2 * a / s := by
      intro e _
      have h1 := (div_le_one hden0).mpr (hA e)
      refine ⟨by linarith, ?_⟩
      have h2 : 1 - Aw 𝒯 w L e / den = (den - Aw 𝒯 w L e) / den := by field_simp
      rw [h2, div_le_div_iff₀ hden0 hs0]
      have h3 := hAl e
      have h4 : den - Aw 𝒯 w L e ≤ 2 * a * s := by rw [hden]; linarith
      have h5 : (den - Aw 𝒯 w L e) * s ≤ 2 * a * s * s :=
        mul_le_mul_of_nonneg_right h4 hs0.le
      have h6 : 2 * a * s * s ≤ 2 * a * den := by
        have : 0 ≤ 2 * a * (a * s) := by positivity
        rw [hden]; linarith
      linarith
    exact pe_disc (𝒯 := 𝒯) (w := w) (N := fun _ : Unit => M) q den (2 * a / s) hq0.le L hκ' ()
  -- per-event bound on the potential
  have hnx : ∀ ev, p ev ≠ 0 → PhiG M q a lam T (nx T x ev) ≤
      lam ^ W * (lam ^ (dk ev ∩ M).card * β ^ (Y - (ks ev ∩ M).card)) ∧
      (ks ev ∩ M).card ≤ Y := by
    intro ev hev
    have hsub : ks ev ⊆ L := (hos.supp ev hev).1
    have hkY : (ks ev ∩ M).card ≤ Y := by
      apply Finset.card_le_card
      intro g hg; rw [Finset.mem_inter] at hg ⊢; exact ⟨hg.2, hsub hg.1⟩
    refine ⟨?_, hkY⟩
    have hck : ck (nx T x ev) = i + 1 := ck_nx hT ev
    have eY : (M ∩ (nx T x ev).1).card = Y - (ks ev ∩ M).card := by
      show (M ∩ (L \ ks ev)).card = _
      have : M ∩ (L \ ks ev) = (M ∩ L) \ (ks ev ∩ M) := by
        ext g; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [this, Finset.card_sdiff_of_subset]
      intro g hg; rw [Finset.mem_inter] at hg ⊢; exact ⟨hg.2, hsub hg.1⟩
    have eW : (M ∩ (nx T x ev).2.1).card ≤ W + (dk ev ∩ M).card := by
      show (M ∩ (x.2.1 ∪ dk ev)).card ≤ _
      have : M ∩ (x.2.1 ∪ dk ev) ⊆ (M ∩ x.2.1) ∪ (dk ev ∩ M) := by
        intro g hg; simp only [Finset.mem_inter, Finset.mem_union] at hg ⊢; tauto
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    unfold PhiG
    rw [hck, eY, ← hρ, ← hβ]
    have h1 : lam ^ (M ∩ (nx T x ev).2.1).card ≤ lam ^ (W + (dk ev ∩ M).card) :=
      pow_le_pow_right₀ hlam eW
    rw [pow_add] at h1
    have h2 : (0 : ℝ) ≤ β ^ (Y - (ks ev ∩ M).card) := by positivity
    exact (mul_le_mul_of_nonneg_right h1 h2).trans_eq (by ring)
  -- the target value
  have hPhix : PhiG M q a lam T x = lam ^ W * Real.sqrt (1 + r) ^ Y := rfl
  rw [hPhix]
  have hW0 : (0 : ℝ) ≤ lam ^ W := by positivity
  have hstep1 : ∑ ev, p ev * PhiG M q a lam T (nx T x ev) ≤
      ∑ ev, p ev * (lam ^ W * (lam ^ (dk ev ∩ M).card * β ^ (Y - (ks ev ∩ M).card))) :=
    sum_le_of_pos p _ _ hpn fun ev hev => (hnx ev hev).1
  refine hstep1.trans ?_
  simp_rw [show ∀ ev, p ev * (lam ^ W * (lam ^ (dk ev ∩ M).card *
      β ^ (Y - (ks ev ∩ M).card))) = lam ^ W * (p ev * (lam ^ (dk ev ∩ M).card *
      β ^ (Y - (ks ev ∩ M).card))) from fun ev => by ring]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hW0
  have hr0 : 0 ≤ r := rrG_nonneg hq0.le hq1 ha0.le hlam hT.le
  have hb2 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  have hb0 : 0 ≤ Real.sqrt (1 + r) := Real.sqrt_nonneg _
  rcases (show Y = 0 ∨ Y = 1 ∨ 2 ≤ Y by omega) with hY0 | hY1 | hY2
  · -- `Y = 0`
    rw [show Real.sqrt (1 + r) ^ Y = 1 by rw [hY0, pow_zero]]
    have : ∀ ev, p ev ≠ 0 → lam ^ (dk ev ∩ M).card * β ^ (Y - (ks ev ∩ M).card) ≤ 1 := by
      intro ev hev
      have hk := (hnx ev hev).2
      rw [hY0] at hk
      have hk0 : (ks ev ∩ M).card = 0 := by omega
      rcases kd_adm hos M hM2 ev hev with ⟨hd, -⟩ | ⟨-, hk1⟩
      · rw [hd, hk0, hY0]; simp only [pow_zero, Nat.sub_zero, mul_one, le_refl]
      · omega
    calc ∑ ev, p ev * (lam ^ (dk ev ∩ M).card * β ^ (Y - (ks ev ∩ M).card))
        ≤ ∑ ev, p ev * 1 := sum_le_of_pos p _ _ hpn this
      _ = 1 := by simp [hp1]
  · -- `Y = 1`
    have hval : ∀ ev, p ev ≠ 0 → lam ^ (dk ev ∩ M).card * β ^ (Y - (ks ev ∩ M).card) ≤
        β - (β - 1) * (ks ev ∩ M).card + (lam - 1) * (dk ev ∩ M).card := by
      intro ev hev
      have hk := (hnx ev hev).2
      rw [hY1] at hk ⊢
      rcases kd_adm hos M hM2 ev hev with ⟨hd, -⟩ | ⟨hd, hk1⟩
      · rcases (show (ks ev ∩ M).card = 0 ∨ (ks ev ∩ M).card = 1 by omega) with hk0 | hk1
        · rw [hd, hk0]; simp
        · rw [hd, hk1]; simp
      · rw [hd, hk1]; simp
    have hsum := sum_le_of_pos p _ _ hpn hval
    have e1 : ∑ ev, p ev * (β - (β - 1) * ((ks ev ∩ M).card : ℝ) + (lam - 1) * (dk ev ∩ M).card)
        = β * ∑ ev, p ev - (β - 1) * ∑ ev, p ev * ((ks ev ∩ M).card : ℝ) +
          (lam - 1) * ∑ ev, p ev * ((dk ev ∩ M).card : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ev _ => by ring
    rw [e1, hp1, hEK] at hsum
    rw [hY1] at hED hsum ⊢
    push_cast at hED hsum
    have hy1 := y1_boundG β lam κ q hβ1 hlam hκ0 hκ2 hq0.le hq1.le
    have e2 : (1 - q) * β ^ 2 + q * (1 + 2 * lam * (lam - 1) * κ) ≤ 1 + r := by
      rw [hβ2]; linarith
    have hy2 : Real.sqrt ((1 - q) * β ^ 2 + q * (1 + 2 * lam * (lam - 1) * κ))
        ≤ Real.sqrt (1 + r) := Real.sqrt_le_sqrt e2
    rw [pow_one]
    have : (lam - 1) * ∑ ev, p ev * ((dk ev ∩ M).card : ℝ) ≤ (lam - 1) * (q * κ) := by
      apply mul_le_mul_of_nonneg_left (by linarith) hl1
    linarith
  · -- `Y ≥ 2`
    have hval : ∀ ev, p ev ≠ 0 → lam ^ (dk ev ∩ M).card * β ^ (Y - (ks ev ∩ M).card) ≤
        β ^ Y * (1 - (ks ev ∩ M).card * (β ^ 2 - 1) / (2 * β ^ 2) +
          (dk ev ∩ M).card * (lam - 1) / β) := by
      intro ev hev
      exact ev_boundG β lam hβ1 hlam Y _ _ (hnx ev hev).2 (kd_adm hos M hM2 ev hev)
    have hsum := sum_le_of_pos p _ _ hpn hval
    have e1 : ∑ ev, p ev * (β ^ Y * (1 - ((ks ev ∩ M).card : ℝ) * (β ^ 2 - 1) / (2 * β ^ 2) +
          ((dk ev ∩ M).card : ℝ) * (lam - 1) / β))
        = β ^ Y * (∑ ev, p ev - (β ^ 2 - 1) / (2 * β ^ 2) * ∑ ev, p ev * ((ks ev ∩ M).card : ℝ) +
          (lam - 1) / β * ∑ ev, p ev * ((dk ev ∩ M).card : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun ev _ => by ring
    rw [e1, hp1, hEK] at hsum
    refine hsum.trans ?_
    set z := Real.sqrt (1 + r) / β with hz
    have hz0 : 0 ≤ z := by positivity
    have hzb : Real.sqrt (1 + r) = β * z := by rw [hz]; field_simp
    have hz2 : z ^ 2 = (1 + r) / β ^ 2 := by rw [hz, div_pow, hb2]
    have hbern := bern2 z hz0 Y hY2
    rw [hzb, mul_pow]
    have hβY : 0 < β ^ Y := by positivity
    apply mul_le_mul_of_nonneg_left _ hβY.le
    refine le_trans ?_ hbern
    rw [hz2]
    have hYR : (2 : ℝ) ≤ Y := by exact_mod_cast hY2
    have hβ2' : (0 : ℝ) < β ^ 2 := by positivity
    have e3 : (q * (2 * lam * (lam - 1) * κ) - q * ρ) / β ^ 2 ≤ (1 + r) / β ^ 2 - 1 := by
      have : (1 + r) / β ^ 2 - 1 = (r - ρ) / β ^ 2 := by rw [hβ2]; field_simp; ring
      rw [this]
      apply div_le_div_of_nonneg_right _ hβ2'.le
      linarith
    have e4 : (β ^ 2 - 1) / (2 * β ^ 2) = ρ / (2 * β ^ 2) := by rw [hβ2]; ring
    rw [e4]
    have hc : (lam - 1) / β ≤ lam * (lam - 1) / β ^ 2 := by
      rw [div_le_div_iff₀ hβ0 hβ2']
      have : (lam - 1) * β ≤ lam * (lam - 1) := by linarith [mul_le_mul_of_nonneg_left hβl hl1]
      linarith [mul_le_mul_of_nonneg_left this hβ0.le]
    have hED' : (lam - 1) / β * ∑ ev, p ev * ((dk ev ∩ M).card : ℝ)
        ≤ lam * (lam - 1) / β ^ 2 * (q * κ * Y) := by
      have h0 : 0 ≤ (lam - 1) / β := div_nonneg hl1 hβ0.le
      calc (lam - 1) / β * ∑ ev, p ev * ((dk ev ∩ M).card : ℝ)
          ≤ (lam - 1) / β * (q * κ * Y) := mul_le_mul_of_nonneg_left hED h0
        _ ≤ lam * (lam - 1) / β ^ 2 * (q * κ * Y) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hq0.le hκ0) (Nat.cast_nonneg _))
    have hY0' : (0 : ℝ) ≤ (Y : ℝ) / 2 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have e5 : 1 + (Y : ℝ) / 2 * ((q * (2 * lam * (lam - 1) * κ) - q * ρ) / β ^ 2) =
        1 - ρ / (2 * β ^ 2) * (q * Y) + lam * (lam - 1) / β ^ 2 * (q * κ * Y) := by
      field_simp; ring
    have e6 : 1 + (Y : ℝ) / 2 * ((q * (2 * lam * (lam - 1) * κ) - q * ρ) / β ^ 2)
        ≤ 1 + (Y : ℝ) / 2 * ((1 + r) / β ^ 2 - 1) := by
      have := mul_le_mul_of_nonneg_left e3 hY0'
      linarith
    linarith

omit [Fintype α] in
theorem phiG_nonneg (M : Finset α) {lam : ℝ} (hlam : 0 ≤ lam) (x : St α T) :
    0 ≤ PhiG M q a lam T x := by
  unfold PhiG; positivity

theorem phiG_super (hS : Sys 𝒯 w N m) (hP : Par m q a T) (M : Finset α)
    (hM2 : ∀ f ∈ 𝒯, (f ∩ M).card ≤ 2) {lam : ℝ} (hlam : 1 ≤ lam)
    (hcap : 4 * lam * (lam - 1) * a ≤ (lam ^ 2 - 1) * sq q T) (x : St α T) :
    ∑ y, KK 𝒯 w N m q a T x y * PhiG M q a lam T y ≤ PhiG M q a lam T x := by
  by_cases hx : GoodS 𝒯 w N m q a T x ∧ ck x < T
  · rw [KK_sum hx.1 hx.2]
    exact phiG_step hS hP M hM2 hlam hcap x hx.1 hx.2
  · have hK := KK_isKernel hS hP
    have h0 : ∀ y, y ≠ x → KK 𝒯 w N m q a T x y = 0 := by
      intro y hy
      rcases (hK.nonneg x y).eq_or_lt with h | h
      · exact h.symm
      · exact absurd (KK_frozen hx y h) hy
    have h1 : KK 𝒯 w N m q a T x x = 1 := by
      have := hK.sum_one x
      rwa [Finset.sum_eq_single x (fun y _ hy => h0 y hy) (by simp)] at this
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [h0 y hy, zero_mul]) (by simp), h1, one_mul]

end WinCoreG

/-! ## Packing with windows -/

section WinAssembleG
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {D q a : ℝ} {T : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Equalized packing with windows, Freedman form** (C2): if the edge, degree and
window failure weights sum below one, there is an edge-disjoint packing leaving at most
`5 D s_T + D (10 q a T + a/2)` uncovered edges at every vertex and fewer than `K` uncovered edges
in every window `M j`. -/
theorem eq_core_winG (hS : Sys 𝒯 w N D) (hP : Par D q a T) {ω ℓ ρ c V0 M0 b0 δ : ℝ}
    (hW : WMax 𝒯 w D ω) (hl : Loss 𝒯 w D ℓ) (hC : EConst D q a T ω ℓ ρ c V0 M0 b0 δ)
    (Λ : ℝ) (hΛ1 : 1 ≤ Λ) (hΛ : T * q ≤ Λ)
    {κw : Type*} [Fintype κw] (M : κw → Finset α) (hM2 : ∀ j, ∀ f ∈ 𝒯, (f ∩ M j).card ≤ 2)
    {lam : ℝ} (hlam : 1 < lam) (hcap : 4 * lam * (lam - 1) * a ≤ (lam ^ 2 - 1) * sq q T)
    (K : ℕ)
    (hcount : failG α ι D q a Λ δ b0 V0 T +
      ∑ j, Real.sqrt (1 + rrG q a lam T 0) ^ (M j).card / lam ^ K < 1) :
    ∃ P ⊆ 𝒯, (∀ f ∈ P, ∀ f' ∈ P, f ≠ f' → Disjoint f f') ∧
      (∀ v, (((N v).filter (fun e => ∀ f ∈ P, e ∉ f)).card : ℝ)
        ≤ 5 * D * sq q T + D * (10 * q * a * T + a / 2)) ∧
      ∀ j, ((M j).filter (fun e => ∀ f ∈ P, e ∉ f)).card < K := by
  classical
  have hK := KK_isKernel hS hP
  have hm := hS.hm
  obtain ⟨hq0, hq16, -⟩ := par_q hm hP
  have hq1 : q < 1 := by linarith
  have hlam0 : 0 < lam := by linarith
  have hc : (0 : ℝ) < lam ^ K := by positivity
  set B' : Option κw → St α T → Prop := fun i y => match i with
    | none => ¬ GoodS 𝒯 w N D q a T y
    | some j => lam ^ K ≤ PhiG (M j) q a lam T y with hB'
  have hPr : Pr (KK 𝒯 w N D q a T) T (x0 α T)
      (fun y => ∃ i ∈ (Finset.univ : Finset (Option κw)), B' i y) < 1 := by
    refine lt_of_le_of_lt (Pr_union hK _ B' T (x0 α T)) ?_
    rw [Fintype.sum_option]
    refine lt_of_le_of_lt (add_le_add (pr_bad_G hS hP hW hl hC Λ hΛ1 hΛ)
      (Finset.sum_le_sum fun j _ => markov_super hK (PhiG (M j) q a lam T)
        (phiG_nonneg (M j) hlam0.le) (phiG_super hS hP (M j) (hM2 j) hlam.le hcap) _ hc T
        (x0 α T))) ?_
    have e : ∀ j, PhiG (M j) q a lam T (x0 α T)
        = Real.sqrt (1 + rrG q a lam T 0) ^ (M j).card := by
      intro j
      show lam ^ (M j ∩ ∅).card * Real.sqrt (1 + rrG q a lam T 0) ^ (M j ∩ Finset.univ).card = _
      simp
    simp only [e]
    exact hcount
  obtain ⟨y, hr, hy⟩ := exists_reach hK _ T (x0 α T) hPr
  push Not at hy
  have hG : GoodS 𝒯 w N D q a T y := by
    by_contra h; exact hy none (Finset.mem_univ _) h
  have h0 : PInv 𝒯 (x0 α T) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (∅ : Finset (Finset α)) ⊆ 𝒯
      exact Finset.empty_subset _
    · intro f hf; exact absurd hf (Finset.notMem_empty f)
    · intro f hf; exact absurd hf (Finset.notMem_empty f)
    · intro e; exact Or.inl (Finset.mem_univ e)
  have hinv := reach_inv hS hP T _ y h0 hr
  have hck : ck y = T := by
    have := reach_ck T _ y hr hG (by show 0 + T ≤ T; omega)
    rw [this]; show 0 + T = T; omega
  refine ⟨y.2.2.1, hinv.1, hinv.2.1, fun v => ?_, fun j => ?_⟩
  · have hsub : (N v).filter (fun e => ∀ f ∈ y.2.2.1, e ∉ f) ⊆ (N v ∩ y.1) ∪ (N v ∩ y.2.1) := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases hinv.2.2.2 e with h | h | ⟨f, hf, hef⟩
      · simp [he.1, h]
      · simp [he.1, h]
      · exact absurd hef (he.2 f hf)
    have h1 : (((N v).filter (fun e => ∀ f ∈ y.2.2.1, e ∉ f)).card : ℝ)
        ≤ ((N v ∩ y.1).card : ℝ) + ((N v ∩ y.2.1).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := hG.2.1 v
    have h3 := hG.2.2 v
    rw [hck] at h2 h3
    linarith
  · have hsub : (M j).filter (fun e => ∀ f ∈ y.2.2.1, e ∉ f) ⊆ (M j ∩ y.1) ∪ (M j ∩ y.2.1) := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases hinv.2.2.2 e with h | h | ⟨f, hf, hef⟩
      · simp [he.1, h]
      · simp [he.1, h]
      · exact absurd hef (he.2 f hf)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : PhiG (M j) q a lam T y < lam ^ K := by
      have := hy (some j) (Finset.mem_univ _)
      simp only [hB', not_le] at this
      exact this
    have e : PhiG (M j) q a lam T y = lam ^ ((M j ∩ y.2.1).card + (M j ∩ y.1).card) := by
      unfold PhiG
      rw [hck, rrG_T hq0.le hq1, pow_add]
      have : Real.sqrt (1 + (lam ^ 2 - 1)) = lam := by
        rw [show 1 + (lam ^ 2 - 1) = lam ^ 2 by ring]
        exact Real.sqrt_sq hlam0.le
      rw [this]
    rw [e] at h2
    have h3 := (pow_lt_pow_iff_right₀ hlam).mp h2
    omega

end WinAssembleG

/-! ## The window packing's instance: `a = 7 √(ln D / D)`, stop at `5a`, raw loss `4 / D`, `λ = e^{1/100}`

Constants: `ω = 2` (`w ≤ 2/D`), `kc = 2` (`Geo 𝒯 2`, so `ℓ = 4`),
`ρ = 1/5`, `c = 2`, `V0 = 9.61`, `M0 = 4.01`, `b0 = 4/25`, `δ = 1/1000`; the edge exponent is
`XE = .999² · 49 ln D / (2 bk(.16) · 9.61) ≥ 4.75 ln D`.  Floor `D ≥ 2^80`. -/

section GNum

/-- `a = 7 √(ln D / D)` -/
noncomputable def aG (D : ℝ) : ℝ := 7 * Real.sqrt (Real.log D / D)

/-- `Λ = ln (1 / (5a))`, an upper bound for `q T` -/
noncomputable def ΛG (D : ℝ) : ℝ := Real.log (1 / (5 * aG D))

/-- the leftover degree `D a (26 + 10 Λ)` -/
noncomputable def δG (D : ℝ) : ℝ := D * aG D * (26 + 10 * ΛG D)

/-- the window bound `50 Dw a (5.01 (e^{1/50} - 1) + 4 e^{1/100} (e^{1/100} - 1) Λ)
+ 100 ln (4 (n + 1)) + 1` for windows of size `≤ Dw`, `n` windows -/
noncomputable def WbG (D Dw n : ℝ) : ℝ :=
  50 * Dw * aG D * (501 / 100 * (Real.exp (1 / 50) - 1)
    + 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) * ΛG D)
  + 100 * Real.log (4 * (n + 1)) + 1

lemma log_ge_55 (D : ℝ) (hD : (2 : ℝ) ^ 80 ≤ D) : 55 ≤ Real.log D := by
  have h0 : (0 : ℝ) < 2 ^ 80 := by positivity
  have h1 := Real.log_le_log h0 hD
  rw [Real.log_pow] at h1
  have := Real.log_two_gt_d9
  push_cast at h1
  linarith

lemma D_ge_poly (D : ℝ) (hD : (2 : ℝ) ^ 80 ≤ D) : 10115 * Real.log D ^ 3 ≤ D := by
  have hL := log_ge_55 D hD
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  set L := Real.log D with hLd
  have hDL : D = Real.exp L := (Real.exp_log hD0).symm
  have h1 := Real.pow_div_factorial_le_exp L (show 0 ≤ L by linarith) 8
  simp [Nat.factorial] at h1
  have h5 : (55 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL 5
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have e : L ^ 8 = L ^ 5 * L ^ 3 := by ring
  rw [hDL]
  nlinarith

lemma exp_big1 (L : ℝ) (hL : 55 ≤ L) : 2176 * L ≤ Real.exp (3 * L / 4) := by
  have h1 := Real.pow_div_factorial_le_exp (3 * L / 4) (show 0 ≤ 3 * L / 4 by linarith) 5
  simp [Nat.factorial] at h1
  have h4 : (55 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
  have e : (3 * L / 4) ^ 5 = (3 / 4) ^ 5 * L ^ 4 * L := by ring
  nlinarith

lemma exp_big2 (L : ℝ) (hL : 55 ≤ L) : 544 * L ≤ Real.exp L := by
  have h1 := Real.pow_div_factorial_le_exp L (show 0 ≤ L by linarith) 4
  simp [Nat.factorial] at h1
  have h3 : (55 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have e : L ^ 4 = L ^ 3 * L := by ring
  nlinarith

/-- The basic size facts of `a = aG D`. -/
lemma aG_facts (D : ℝ) (hD : (2 : ℝ) ^ 80 ≤ D) :
    0 < aG D ∧ aG D ^ 2 * D = 49 * Real.log D ∧ 1920 * Real.log D ^ 2 ≤ 5 * aG D * D ∧
      704 * Real.log D ^ 2 ≤ aG D * D ∧ 5 * aG D * Real.exp 1 ≤ 1 := by
  have hL := log_ge_55 D hD
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hP := D_ge_poly D hD
  set L := Real.log D with hLd
  have hLD : 0 < L / D := by positivity
  have ha0 : 0 < aG D := by unfold aG; positivity
  have ha2 : aG D ^ 2 * D = 49 * L := by
    unfold aG
    rw [mul_pow, Real.sq_sqrt hLD.le]; field_simp; ring
  have hsq : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ 2 ≤ v ^ 2 → u ≤ v := fun u v hu hv h =>
    (pow_le_pow_iff_left₀ hu hv (by norm_num : (2:ℕ) ≠ 0)).mp h
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  refine ⟨ha0, ha2, ?_, ?_, ?_⟩
  · apply hsq _ _ (by positivity) (by positivity)
    have : (5 * aG D * D) ^ 2 = 25 * (aG D ^ 2 * D) * D := by ring
    rw [this, ha2]
    have e : (1920 * L ^ 2) ^ 2 = 3686400 * L ^ 3 * L := by ring
    rw [e]
    nlinarith
  · apply hsq _ _ (by positivity) (by positivity)
    have : (aG D * D) ^ 2 = (aG D ^ 2 * D) * D := by ring
    rw [this, ha2]
    have e : (704 * L ^ 2) ^ 2 = 495616 * L ^ 3 * L := by ring
    rw [e]
    nlinarith
  · have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    apply hsq _ _ (by positivity) (by norm_num)
    have e : (5 * aG D * Real.exp 1) ^ 2 * D = 25 * (aG D ^ 2 * D) * Real.exp 1 ^ 2 := by ring
    have h1 : 25 * (49 * L) * Real.exp 1 ^ 2 ≤ D := by
      have : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      have : 25 * (49 * L) * Real.exp 1 ^ 2 ≤ 25 * 49 * L * 7.39 := by nlinarith
      have : (55:ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
      nlinarith
    rw [ha2] at e
    rw [one_pow]
    have : (5 * aG D * Real.exp 1) ^ 2 * D ≤ 1 * D := by linarith
    exact le_of_mul_le_mul_right this hD0

end GNum

section GInst
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α}

/-- the window packing's constants satisfy `EConst` (raw loss `4/D` from `Geo 𝒯 2`, `w ≤ 2/D`). -/
lemma econst_G {D q a : ℝ} {T : ℕ} (hD : (2 : ℝ) ^ 80 ≤ D) (hq : q = 1 / (16 * D ^ 2))
    (ha0 : 0 < a) (hsT : 5 * a < sq q T) (hδ : 2000 ≤ a * sq q T * D) :
    EConst D q a T 2 4 (1 / 5) 2 (961 / 100) (401 / 100) (4 / 25) (1 / 1000) := by
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hD6 : (10 : ℝ) ^ 6 ≤ D := le_trans (by norm_num) hD
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqD : q * D ≤ 1 / 10 ^ 6 := by
    rw [hq, show 1 / (16 * D ^ 2) * D = 1 / (16 * D) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hq6 : q ≤ 1 / 10 ^ 6 := by
    have : q ≤ q * D := le_mul_of_one_le_right hq0.le (by linarith)
    linarith
  have h1q2 : 1 - 2 * q ≤ (1 - q) ^ 2 := by nlinarith
  have h1q4 : 1 - 4 * q ≤ (1 - q) ^ 4 := by
    have : (1 - q) ^ 4 = ((1 - q) ^ 2) ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ 1 - 2 * q := by linarith
    have : (1 - 2 * q) ^ 2 ≤ ((1 - q) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1q2 2
    nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, le_rfl, ?_, ?_, ?_,
    by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · unfold bk; norm_num
  · linarith

set_option maxHeartbeats 8000000 in
/-- **Equalized packing with windows (window-packing instance)**, for `D ≥ 2^80`:
`a = 7 √(ln D / D)`, `q = 1/(16 D²)`, stop just below `s = 5a`, raw loss `4/D`
(`w ≤ 2/D` and `Geo 𝒯 2`).  Every vertex keeps at most `δG D = D a (26 + 10 Λ)` uncovered
edges (`Λ = ln (1/(5a)) ≤ ½ ln D`), and every window of size `≤ Dw` at most
`WbG D Dw n ≈ a Dw (5.05 + 2.03 Λ) + 100 ln(4(n+1)) + 1` (`n` windows). -/
theorem eq_G (D : ℝ) (hD : (2 : ℝ) ^ 80 ≤ D) (hS : Sys 𝒯 w N D) (hW : WMax 𝒯 w D 2)
    (hgeo : Geo 𝒯 2) {κw : Type*} [Fintype κw] (M : κw → Finset α)
    (hM2 : ∀ j, ∀ f ∈ 𝒯, (f ∩ M j).card ≤ 2) (Dw : ℝ) (hDw : 0 ≤ Dw)
    (hMw : ∀ j, ((M j).card : ℝ) ≤ Dw) :
    ∃ P ⊆ 𝒯, (∀ f ∈ P, ∀ f' ∈ P, f ≠ f' → Disjoint f f') ∧
      (∀ v, (((N v).filter (fun e => ∀ f ∈ P, e ∉ f)).card : ℝ) ≤ δG D) ∧
      ∀ j, (((M j).filter (fun e => ∀ f ∈ P, e ∉ f)).card : ℝ) ≤ WbG D Dw (Fintype.card κw) := by
  classical
  obtain ⟨ha0, ha2, hY4, hW4, hae⟩ := aG_facts D hD
  have hL := log_ge_55 D hD
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hD1 : (1 : ℝ) ≤ D := le_trans (by norm_num) hD
  have hDL : D = Real.exp (Real.log D) := (Real.exp_log hD0).symm
  set L := Real.log D with hLd
  set a := aG D with hadef
  set q := 1 / (16 * D ^ 2) with hqdef
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hq16 : q ≤ 1 / 16 := by
    rw [hqdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hq3 : q ≤ 1 / 1000 := by
    rw [hqdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (10 : ℝ) ^ 6 ≤ D := le_trans (by norm_num) hD
    nlinarith
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h5a0 : 0 < 5 * a := by positivity
  have h5a1 : 5 * a < 1 := by
    have : 5 * a * 1 < 5 * a * Real.exp 1 := mul_lt_mul_of_pos_left he1 h5a0
    linarith
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_T q (5 * a) hq0 hq16 h5a0 h5a1
  have h1q : 0 < 1 - q := by linarith
  have hsT0 : 0 < sq q T := lt_trans h5a0 hT3
  have hsT501 : sq q T ≤ 501 / 100 * a := by
    rw [sq_succ] at hT1
    have : sq q T ≤ 5 * a / (1 - q) := by rw [le_div_iff₀ h1q]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ h1q]; linarith [mul_le_mul_of_nonneg_left hq3 ha0.le]
  -- `Λ`
  set Λ := ΛG D with hΛdef
  have hΛe : Λ = Real.log (1 / (5 * a)) := rfl
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛe, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h5a0]
    linarith
  have hΛL : Λ ≤ L := by
    rw [hΛe, hLd]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ h5a0]
    have : (1 : ℝ) ≤ 1920 * L ^ 2 := by linarith [mul_le_mul hL hL (by norm_num) (by linarith)]
    linarith
  have hTq : (T : ℝ) * q ≤ Λ := by
    have h1 : sq q T ≤ Real.exp (-(q * T)) := by
      have : Real.exp (-(q * T)) = Real.exp (-q) ^ T := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this]
      exact pow_le_pow_left₀ h1q.le (by linarith [Real.add_one_le_exp (-q)]) T
    have h2 : 5 * a < Real.exp (-(q * T)) := lt_of_lt_of_le hT3 h1
    have h3 : Real.log (5 * a) < -(q * T) := (Real.log_lt_iff_lt_exp h5a0).mpr h2
    have h4 : Λ = -Real.log (5 * a) := by rw [hΛe, one_div, Real.log_inv]
    rw [h4]; linarith
  -- the process parameters
  have hLa : 245 * L ≤ D * a * sq q T := by
    have : D * a * (5 * a) ≤ D * a * sq q T :=
      mul_le_mul_of_nonneg_left hT3.le (by positivity)
    linarith
  have hP : Par D q a T := ⟨rfl, ha0, by linarith, by linarith⟩
  have hl : Loss 𝒯 w D 4 := by
    have := loss_of_geo hS hW (by norm_num) hD0 hgeo (by norm_num)
    norm_num at this
    exact this
  have hC := econst_G (T := T) hD rfl ha0 hT3 (by linarith)
  -- the window parameters
  set lam := Real.exp (1 / 100) with hlamdef
  have hlam : 1 < lam := Real.one_lt_exp_iff.mpr (by norm_num)
  have hlam2 : lam ^ 2 = Real.exp (1 / 50) := by
    rw [hlamdef, ← Real.exp_nat_mul]; norm_num
  have hcap : 4 * lam * (lam - 1) * a ≤ (lam ^ 2 - 1) * sq q T := by
    have h1 : 0 ≤ lam - 1 := by linarith
    have : (lam ^ 2 - 1) * sq q T = (lam - 1) * ((lam + 1) * sq q T) := by ring
    rw [this, show 4 * lam * (lam - 1) * a = (lam - 1) * (4 * lam * a) by ring]
    apply mul_le_mul_of_nonneg_left _ h1
    linarith [mul_le_mul_of_nonneg_left hT3.le (by linarith : (0:ℝ) ≤ lam + 1), mul_pos ha0 (by linarith : (0:ℝ) < lam)]
  set r0' := a * (501 / 100 * (Real.exp (1 / 50) - 1)
    + 4 * Real.exp (1 / 100) * (Real.exp (1 / 100) - 1) * Λ) with hr0'
  have hr0 : rrG q a lam T 0 ≤ r0' := by
    refine (min_le_right _ _).trans ?_
    unfold UG
    have hs00 : sq q 0 = 1 := by simp [T9Eq.sq]
    rw [hs00, div_one, Nat.cast_zero, sub_zero, hlam2]
    have he2 : 0 ≤ Real.exp (1 / 50) - 1 := by
      have := Real.one_lt_exp_iff.mpr (show (0:ℝ) < 1 / 50 by norm_num); linarith
    have h1 : sq q T * (Real.exp (1 / 50) - 1) ≤ 501 / 100 * a * (Real.exp (1 / 50) - 1) :=
      mul_le_mul_of_nonneg_right hsT501 he2
    have h2 : 4 * lam * (lam - 1) * q * a * T ≤ 4 * lam * (lam - 1) * a * Λ := by
      have : 0 ≤ 4 * lam * (lam - 1) * a := by
        have : 0 ≤ lam - 1 := by linarith
        positivity
      have := mul_le_mul_of_nonneg_left hTq this
      linarith
    rw [hr0']
    linarith
  have hr00 : 0 ≤ rrG q a lam T 0 := rrG_nonneg hq0.le (by linarith) ha0.le hlam.le (Nat.zero_le _)
  set n := Fintype.card κw with hn
  have hn4 : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
  have hlog4 : 0 ≤ Real.log (4 * ((n : ℝ) + 1)) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith)
  set X := 50 * Dw * r0' + 100 * Real.log (4 * ((n : ℝ) + 1)) with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ r0' := le_trans hr00 hr0
    positivity
  set K := ⌈X⌉₊ with hK
  -- the failure weight
  have hfail : failG α ι D q a Λ (1 / 1000) (4 / 25) (961 / 100) T < 1 / 2 := by
    unfold failG
    have hα := hS.cardE
    have hι := hS.cardV
    have hT : (T : ℝ) + 1 ≤ 17 * D ^ 2 * L := by
      have e : (T : ℝ) = ((T : ℝ) * q) * (16 * D ^ 2) := by rw [hqdef]; field_simp
      have h1 : ((T : ℝ) * q) * (16 * D ^ 2) ≤ L * (16 * D ^ 2) :=
        mul_le_mul_of_nonneg_right (hTq.trans hΛL) (by positivity)
      linarith [mul_le_mul (one_le_pow₀ hD1 : (1:ℝ) ≤ D ^ 2) hL (by norm_num) (by positivity)]
    have hXE : 19 / 4 * L ≤ (1 - 1 / 1000) ^ 2 * a ^ 2 * D / (2 * bk (4 / 25) * (961 / 100)) := by
      rw [mul_assoc ((1 - 1 / 1000) ^ 2), ha2]
      unfold bk
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have hXY : 4 * L ≤ D * sq q T / (480 * Λ) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 4 * L * (480 * Λ) ≤ 4 * L * (480 * L) := by linarith [mul_le_mul_of_nonneg_left hΛL (by linarith : (0:ℝ) ≤ L)]
      have h2 : 5 * a * D ≤ D * sq q T := by linarith [mul_le_mul_of_nonneg_left hT3.le hD0.le]
      linarith
    have hXW : 4 * L ≤ a * D / (176 * Λ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hΛL (by linarith : (0:ℝ) ≤ L)]
    have hD3 : D ^ 3 = Real.exp (3 * L) := by
      rw [hDL, ← Real.exp_nat_mul]; norm_num
    have hD4 : D ^ 4 = Real.exp (4 * L) := by
      rw [hDL, ← Real.exp_nat_mul]; norm_num
    have hb1 := exp_big1 L hL
    have hb2 := exp_big2 L hL
    have hT0 : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
    have hcα : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    have hcι : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    -- the three terms
    have t1 : ((T : ℝ) + 1) * (2 * (Fintype.card α : ℝ) * Real.exp (-((1 - 1 / 1000) ^ 2 * a ^ 2
        * D / (2 * bk (4 / 25) * (961 / 100))))) ≤ 1 / 8 := by
      have h1 : Real.exp (-((1 - 1 / 1000) ^ 2 * a ^ 2 * D / (2 * bk (4 / 25) * (961 / 100))))
          ≤ Real.exp (-(19 / 4 * L)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : ((T : ℝ) + 1) * (2 * (Fintype.card α : ℝ)) ≤ (17 * D ^ 2 * L) * (16 * D ^ 2) :=
        mul_le_mul hT (by linarith) (by positivity) (by positivity)
      have h3 : (17 * D ^ 2 * L) * (16 * D ^ 2) * Real.exp (-(19 / 4 * L))
          = 272 * L * Real.exp (-(3 / 4 * L)) := by
        have : D ^ 2 * D ^ 2 = D ^ 4 := by ring
        rw [show (17 * D ^ 2 * L) * (16 * D ^ 2) = 272 * L * (D ^ 2 * D ^ 2) by ring, this, hD4,
          mul_assoc, ← Real.exp_add]
        ring_nf
      have h4 : 272 * L * Real.exp (-(3 / 4 * L)) ≤ 1 / 8 := by
        have e : Real.exp (-(3 / 4 * L)) * Real.exp (3 * L / 4) = 1 := by
          rw [← Real.exp_add]; ring_nf; simp
        have := Real.exp_pos (-(3 / 4 * L))
        linarith [mul_le_mul_of_nonneg_right hb1 this.le]
      calc ((T : ℝ) + 1) * (2 * (Fintype.card α : ℝ) * Real.exp (-((1 - 1 / 1000) ^ 2 * a ^ 2
            * D / (2 * bk (4 / 25) * (961 / 100)))))
          = ((T : ℝ) + 1) * (2 * (Fintype.card α : ℝ)) * Real.exp (-((1 - 1 / 1000) ^ 2 * a ^ 2
            * D / (2 * bk (4 / 25) * (961 / 100)))) := by ring
        _ ≤ (17 * D ^ 2 * L) * (16 * D ^ 2) * Real.exp (-(19 / 4 * L)) :=
            mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
        _ ≤ 1 / 8 := by rw [h3]; exact h4
    have tY : ∀ Z : ℝ, 4 * L ≤ Z →
        ((T : ℝ) + 1) * ((Fintype.card ι : ℝ) * Real.exp (-Z)) ≤ 1 / 8 := by
      intro Z hZ
      have h1 : Real.exp (-Z) ≤ Real.exp (-(4 * L)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : ((T : ℝ) + 1) * (Fintype.card ι : ℝ) ≤ (17 * D ^ 2 * L) * (4 * D) :=
        mul_le_mul hT hι (by positivity) (by positivity)
      have h3 : (17 * D ^ 2 * L) * (4 * D) * Real.exp (-(4 * L)) = 68 * L * Real.exp (-L) := by
        rw [show (17 * D ^ 2 * L) * (4 * D) = 68 * L * D ^ 3 by ring, hD3, mul_assoc,
          ← Real.exp_add]
        ring_nf
      have h4 : 68 * L * Real.exp (-L) ≤ 1 / 8 := by
        have e : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
        have := Real.exp_pos (-L)
        linarith [mul_le_mul_of_nonneg_right hb2 this.le]
      calc ((T : ℝ) + 1) * ((Fintype.card ι : ℝ) * Real.exp (-Z))
          = ((T : ℝ) + 1) * (Fintype.card ι : ℝ) * Real.exp (-Z) := by ring
        _ ≤ (17 * D ^ 2 * L) * (4 * D) * Real.exp (-(4 * L)) :=
            mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
        _ ≤ 1 / 8 := by rw [h3]; exact h4
    have t2 := tY _ hXY
    have t3 := tY _ hXW
    rw [mul_add, mul_add]
    linarith
  -- the windows
  have hwin : ∑ j, Real.sqrt (1 + rrG q a lam T 0) ^ (M j).card / lam ^ K ≤ 1 / 4 := by
    have hterm : ∀ j, Real.sqrt (1 + rrG q a lam T 0) ^ (M j).card / lam ^ K
        ≤ 1 / (4 * ((n : ℝ) + 1)) := by
      intro j
      set r := rrG q a lam T 0 with hr
      have hsq : Real.sqrt (1 + r) ≤ Real.exp (r / 2) := by
        have e : Real.exp (r / 2) ^ 2 = Real.exp r := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [Real.sqrt_le_left (Real.exp_pos _).le, e]
        linarith [Real.add_one_le_exp r]
      have h1 : Real.sqrt (1 + r) ^ (M j).card ≤ Real.exp (Dw * r0' / 2) := by
        refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq _).trans ?_
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hm := hMw j
        have : ((M j).card : ℝ) * (r / 2) ≤ Dw * (r0' / 2) :=
          mul_le_mul hm (by linarith) (by linarith) hDw
        linarith
      have h2 : lam ^ K = Real.exp ((K : ℝ) / 100) := by
        rw [hlamdef, ← Real.exp_nat_mul]; congr 1; ring
      have h3 : X ≤ (K : ℝ) := Nat.le_ceil X
      rw [h2, div_le_div_iff₀ (Real.exp_pos _) hn4]
      have h4 : Real.exp (Dw * r0' / 2) * (4 * ((n : ℝ) + 1)) ≤ Real.exp (X / 100) := by
        have e : X / 100 = Dw * r0' / 2 + Real.log (4 * ((n : ℝ) + 1)) := by rw [hX]; ring
        rw [e, Real.exp_add, Real.exp_log hn4]
      have h5 : Real.exp (X / 100) ≤ Real.exp ((K : ℝ) / 100) :=
        Real.exp_le_exp.mpr (by linarith)
      have h6 := mul_le_mul_of_nonneg_right h1 hn4.le
      linarith
    calc ∑ j, Real.sqrt (1 + rrG q a lam T 0) ^ (M j).card / lam ^ K
        ≤ ∑ _j : κw, 1 / (4 * ((n : ℝ) + 1)) := Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ) / (4 * ((n : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]; ring
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hn4 (by norm_num)]; linarith
  obtain ⟨P, hP1, hP2, hdeg, hwb⟩ := eq_core_winG hS hP hW hl hC Λ hΛ1 hTq M hM2 hlam hcap K
    (by linarith)
  refine ⟨P, hP1, hP2, fun v => (hdeg v).trans ?_, fun j => ?_⟩
  · unfold δG
    rw [← hadef, ← hΛdef]
    have h1 : 5 * D * sq q T ≤ 5 * D * (501 / 100 * a) :=
      mul_le_mul_of_nonneg_left hsT501 (by positivity)
    have h2 : D * (10 * q * a * T) ≤ D * (10 * a * Λ) := by
      apply mul_le_mul_of_nonneg_left _ hD0.le
      have := mul_le_mul_of_nonneg_left hTq (by positivity : (0:ℝ) ≤ 10 * a)
      linarith
    have h3 : 0 ≤ D * a := by positivity
    linarith [sq_nonneg L]
  · have h1 := hwb j
    have h2 : (K : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0
    have h3 : (((M j).filter (fun e => ∀ f ∈ P, e ∉ f)).card : ℝ) < K := by exact_mod_cast h1
    have e : WbG D Dw (n : ℝ) = X + 1 := by
      unfold WbG; rw [← hadef, ← hΛdef, hX, hr0']; ring
    rw [e]; linarith

end GInst

end OverfullExplicit.Palette.T9G
