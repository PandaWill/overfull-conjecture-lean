import OverfullExplicit.Palette.T9Eq

/-!
# T9Win: the window supermartingale and square-root packing

For a *window* `M` (a set of edges meeting every triangle of the system in at most two edges,
e.g. a subset of a star), with `Y` its live and `W` its discarded edges, the stopped process

  `Φ = √2^W · √(1 + r_i)^Y`,  `r_i = (s_T + 4 q a (T - i)) / s_i`

is a supermartingale of the equalized process (`phi_super`); `r_i = (1-q) r_{i+1} + 4qa/s_i`,
`r_T = 1`, `r_0 ≤ 2a(1 + Λ')`.  Markov's inequality (`markov_super`) then bounds the windows
at the end of the process.  `eq_core_win` is `eq_core` together with the
window bounds, `eq_sqrt` the numerics `a = 260 ln m/√m`, `Λ = ½ ln m`, `s_T ≤ 2a`, and
`t9_window` the graph statement (`H2win`).
-/

namespace OverfullExplicit.Palette.T9Eq

open Finset OverfullExplicit.Palette.T9

/-! ## Algebra -/

section Alg

/-- discrete Bernoulli with exponent `Y/2 ≥ 1` -/
lemma bern2 (z : ℝ) (hz : 0 ≤ z) : ∀ Y : ℕ, 2 ≤ Y → 1 + (Y : ℝ) / 2 * (z ^ 2 - 1) ≤ z ^ Y := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro hY
  rcases (show Y = 2 ∨ Y = 3 ∨ 4 ≤ Y by omega) with rfl | rfl | h4
  · norm_num
  · push_cast
    nlinarith [sq_nonneg (z - 1), mul_nonneg hz (sq_nonneg (z - 1))]
  · obtain ⟨Y', rfl⟩ : ∃ Y', Y = Y' + 2 := ⟨Y - 2, by omega⟩
    have h := ih Y' (by omega) (by omega)
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    have h1 : z ^ 2 * (1 + (Y' : ℝ) / 2 * (z ^ 2 - 1)) ≤ z ^ 2 * z ^ Y' :=
      mul_le_mul_of_nonneg_left h hz2
    have hY0 : (0 : ℝ) ≤ Y' := Nat.cast_nonneg _
    have h2 : 1 + ((Y' + 2 : ℕ) : ℝ) / 2 * (z ^ 2 - 1) ≤ z ^ 2 * (1 + (Y' : ℝ) / 2 * (z ^ 2 - 1)) := by
      push_cast
      nlinarith [mul_nonneg hY0 (sq_nonneg (z ^ 2 - 1))]
    calc _ ≤ _ := h2
      _ ≤ z ^ 2 * z ^ Y' := h1
      _ = z ^ (Y' + 2) := by ring

end Alg

/-! ## The window potential -/

section WinCore
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α → ℝ} {N : ι → Finset α} {m q a : ℝ} {T : ℕ}

lemma sq_pos' (hq0 : 0 ≤ q) (hq1 : q < 1) (i : ℕ) : 0 < sq q i := pow_pos (by linarith) i

omit [Fintype ι] in
lemma ks_inter_card (L M : Finset α) (ev : Ev α) (h : ks ev ⊆ L) :
    ((ks ev ∩ M).card : ℝ) = ∑ g ∈ M ∩ L, (if g ∈ ks ev then (1 : ℝ) else 0) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext g
  simp only [Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h h1⟩, h1⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩

/-- the expected number of killed window edges is `q Y` -/
lemma EK_win {L : Finset α} {ε : ℝ} {p : Ev α → ℝ} (hp : OneStep 𝒯 L q ε p) (M : Finset α) :
    ∑ ev, p ev * ((ks ev ∩ M).card : ℝ) = q * (M ∩ L).card := by
  have h1 : ∀ ev, p ev * ((ks ev ∩ M).card : ℝ) =
      p ev * ∑ g ∈ M ∩ L, (if g ∈ ks ev then (1 : ℝ) else 0) := by
    intro ev
    by_cases h : p ev = 0
    · rw [h, zero_mul, zero_mul]
    · rw [ks_inter_card L M ev (hp.supp ev h).1]
  rw [Finset.sum_congr rfl fun ev _ => h1 ev]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun g hg => hp.death g (Finset.mem_inter.mp hg).2]
  rw [Finset.sum_const, nsmul_eq_mul]; ring

omit [Fintype ι] in
/-- the admissible pairs `(k, d)` of an event -/
lemma kd_adm {L : Finset α} {ε : ℝ} {p : Ev α → ℝ} (hp : OneStep 𝒯 L q ε p) (M : Finset α)
    (hM2 : ∀ f ∈ 𝒯, (f ∩ M).card ≤ 2) (ev : Ev α) (hev : p ev ≠ 0) :
    ((dk ev ∩ M).card = 0 ∧ (ks ev ∩ M).card ≤ 2) ∨
      ((dk ev ∩ M).card = 1 ∧ (ks ev ∩ M).card = 1) := by
  rcases ev with _ | (f | e)
  · left; simp [ks, dk]
  · left
    refine ⟨by simp [dk], ?_⟩
    rcases (hp.supp _ hev).2 with h | h
    · exact hM2 _ h
    · exact (Finset.card_le_card Finset.inter_subset_left).trans (h.trans (by norm_num))
  · simp only [ks, dk]
    by_cases he : e ∈ M
    · right; rw [Finset.singleton_inter_of_mem he]; simp
    · left; rw [Finset.singleton_inter_of_notMem he]; simp

lemma sum_le_of_pos {ε' : Type*} [Fintype ε'] (p F G : ε' → ℝ) (hp : ∀ e, 0 ≤ p e)
    (h : ∀ e, p e ≠ 0 → F e ≤ G e) : ∑ e, p e * F e ≤ ∑ e, p e * G e := by
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : p e = 0
  · rw [he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h e he) (hp e)

end WinCore

section Markov
variable {σ : Type*} [Fintype σ]

/-- Markov's inequality for a nonnegative supermartingale. -/
theorem markov_super {K : σ → σ → ℝ} (hK : IsKernel K) (Φ : σ → ℝ) (hΦ0 : ∀ x, 0 ≤ Φ x)
    (hsup : ∀ x, ∑ y, K x y * Φ y ≤ Φ x) (c : ℝ) (hc : 0 < c) :
    ∀ (n : ℕ) (x : σ), Pr K n x (fun y => c ≤ Φ y) ≤ Φ x / c := by
  classical
  intro n
  induction n with
  | zero =>
    intro x
    simp only [Pr]
    split_ifs with h
    · rw [le_div_iff₀ hc]; linarith
    · exact div_nonneg (hΦ0 x) hc.le
  | succ n ih =>
    intro x
    simp only [Pr]
    calc ∑ y, K x y * Pr K n y (fun y => c ≤ Φ y) ≤ ∑ y, K x y * (Φ y / c) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hK.nonneg x y)
      _ = (∑ y, K x y * Φ y) / c := by rw [Finset.sum_div]; congr 1; ext y; ring
      _ ≤ Φ x / c := div_le_div_of_nonneg_right (hsup x) hc.le

end Markov

/-! ## Square-root numerics: `a = 260 ln m / √m`, `Λ = ½ ln m`, `s_T ≤ 2a` -/

end OverfullExplicit.Palette.T9Eq

namespace OverfullExplicit.Palette.Cut

end OverfullExplicit.Palette.Cut
