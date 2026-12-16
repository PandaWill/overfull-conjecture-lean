import OverfullExplicit.Palette.T9

/-!
# Freedman / Bernstein tails for stopped supermartingales

Finite, counting form, on the kernels of `Palette/T9.lean` (`IsKernel`, `Pr`, `stopK`).

* `bk b = 1/2 + 2b/9`: the Bernstein coefficient.  `exp_le_bk`: `e^t ≤ 1 + t + bk b · t²` for
  every `t ≤ b` (`0 ≤ b ≤ 1`); only an *upper* bound on the increment is needed.
* `bern_step`: one step.  A distribution `p`, an increment `ξ` with mean `≤ 0`, second moment
  `≤ v` and `θ ξ ≤ b` on the support give `E e^{θξ} ≤ e^{bk b θ² v}`.
* `tail_u`: the exponential tail of one quantity on a (frozen-or-moving) kernel, with a step
  dependent exponent `u k`, summed over the steps `[size x, h)`.
* `stopped_freedman`: the stopped tail bound (`T9Eq.stopped_tail_h` with Freedman's variance
  sum).  Each quantity `q ∈ J` has a horizon `H q`, a step dependent variance bound `v q k`,
  an increment bound `θ q ΔZ ≤ b q` and a threshold `c q`; the failure probability is at most
  `∑_q exp(-θ_q (c_q - Z_q x₀) + bk(b_q) θ_q² ∑_{k ∈ [size x₀, H q)} v q k)`.
* `bern_opt`: the optimal `θ = g / (2 β V)` turns `-θ g + β θ² V` into `-g² / (4 β V)`.

Lower tails (submartingales, e.g. the wedge product of H3) are the upper tails of `-Z`.
-/

namespace OverfullExplicit.Palette.Freedman

open Finset OverfullExplicit.Palette.T9

/-! ## The scalar inequality -/

/-- The Bernstein coefficient `1/2 + 2b/9`. -/
noncomputable def bk (b : ℝ) : ℝ := 1 / 2 + 2 * b / 9

lemma bk_half {b : ℝ} (hb : 0 ≤ b) : 1 / 2 ≤ bk b := by
  unfold bk; linarith

lemma bk_le_one {b : ℝ} (hb : b ≤ 1) : bk b ≤ 1 := by
  unfold bk; linarith

lemma bk_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ bk b := by
  unfold bk; positivity

/-- `e^t ≤ 1 + t + t²/2` for `t ≤ 0`. -/
lemma exp_le_quad_neg {t : ℝ} (ht : t ≤ 0) : Real.exp t ≤ 1 + t + t ^ 2 / 2 := by
  set u := -t with hu
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have h1 : ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) ≤ Real.exp u :=
    Real.sum_le_exp_of_nonneg hu0 4
  simp [Finset.sum_range_succ, Nat.factorial] at h1
  have hpos : 0 < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have hprod : 1 ≤ (1 - u + u ^ 2 / 2) * Real.exp u := by
    have h2 : (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
        ≤ (1 - u + u ^ 2 / 2) * Real.exp u := by
      apply mul_le_mul_of_nonneg_left _ hpos.le
      have : (1 : ℝ) + u + u ^ 2 * (1 / 2) + u ^ 3 * (1 / 6) ≤ Real.exp u := by
        convert h1 using 1; ring
      linarith
    have h3 : 1 ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
      have : (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
          = 1 + u ^ 3 / 6 + u ^ 4 / 12 + u ^ 5 / 12 := by ring
      rw [this]
      have := pow_nonneg hu0 3
      have := pow_nonneg hu0 4
      have := pow_nonneg hu0 5
      linarith
    linarith
  have ht' : t = -u := by rw [hu]; ring
  rw [ht', Real.exp_neg]
  have hE := Real.exp_pos u
  rw [inv_le_iff_one_le_mul₀ hE]
  nlinarith

/-- **The Bernstein inequality for one step**: `e^t ≤ 1 + t + bk b · t²` for every `t ≤ b`,
`0 ≤ b ≤ 1`. -/
theorem exp_le_bk {t b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ht : t ≤ b) :
    Real.exp t ≤ 1 + t + bk b * t ^ 2 := by
  rcases le_or_gt t 0 with h | h
  · refine (exp_le_quad_neg h).trans ?_
    have := bk_half hb0
    nlinarith [sq_nonneg t]
  · have h1 := Real.exp_bound' h.le (ht.trans hb1) (n := 3) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h2 : t ^ 3 ≤ b * t ^ 2 := by
      have : t ^ 3 = t * t ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right ht (sq_nonneg t)
    unfold bk
    nlinarith

/-! ## One step -/

/-- **One step of the Bernstein supermartingale.** -/
theorem bern_step {ε : Type*} [Fintype ε] (p ξ : ε → ℝ) (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (θ v b : ℝ) (hθ : 0 ≤ θ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hmean : ∑ y, p y * ξ y ≤ 0) (hvar : ∑ y, p y * ξ y ^ 2 ≤ v)
    (hbd : ∀ y, p y ≠ 0 → θ * ξ y ≤ b) :
    ∑ y, p y * Real.exp (θ * ξ y) ≤ Real.exp (bk b * θ ^ 2 * v) := by
  have h1 : ∑ y, p y * Real.exp (θ * ξ y)
      ≤ ∑ y, (p y + θ * (p y * ξ y) + bk b * θ ^ 2 * (p y * ξ y ^ 2)) := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h0 : p y = 0
    · rw [h0]; simp
    · have := mul_le_mul_of_nonneg_left (exp_le_bk hb0 hb1 (hbd y h0)) (hp0 y)
      nlinarith [this]
  have h2 : ∑ y, (p y + θ * (p y * ξ y) + bk b * θ ^ 2 * (p y * ξ y ^ 2))
      = 1 + θ * ∑ y, p y * ξ y + bk b * θ ^ 2 * ∑ y, p y * ξ y ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1]
  have h3 : bk b * θ ^ 2 * ∑ y, p y * ξ y ^ 2 ≤ bk b * θ ^ 2 * v :=
    mul_le_mul_of_nonneg_left hvar (mul_nonneg (bk_nonneg hb0) (sq_nonneg θ))
  have h4 : θ * ∑ y, p y * ξ y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hmean
  linarith [Real.add_one_le_exp (bk b * θ ^ 2 * v)]

/-- `bern_step` for a kernel row. -/
theorem bern_step_K {σ : Type*} [Fintype σ] {K : σ → σ → ℝ} (hK : IsKernel K) (x : σ)
    (ξ : σ → ℝ) (θ v b : ℝ) (hθ : 0 ≤ θ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hmean : ∑ y, K x y * ξ y ≤ 0) (hvar : ∑ y, K x y * ξ y ^ 2 ≤ v)
    (hbd : ∀ y, 0 < K x y → θ * ξ y ≤ b) :
    ∑ y, K x y * Real.exp (θ * ξ y) ≤ Real.exp (bk b * θ ^ 2 * v) :=
  bern_step (K x) ξ (hK.nonneg x) (hK.sum_one x) θ v b hθ hb0 hb1 hmean hvar
    (fun y hy => hbd y (lt_of_le_of_ne (hK.nonneg x y) (Ne.symm hy)))

/-! ## Tails with a step dependent exponent -/

section Tail
variable {σ : Type*} [Fintype σ]

open Classical in
/-- **Exponential tail of one quantity** on a kernel whose rows are either frozen or move
`size` up by one.  The moment bound at a moving row of size `k < h` is `exp (u k)`. -/
theorem tail_u {K : σ → σ → ℝ} (hK : IsKernel K) (size : σ → ℕ) (h : ℕ) (Z : σ → ℝ)
    (θ c : ℝ) (u : ℕ → ℝ) (hθ : 0 ≤ θ) (hu : ∀ k, 0 ≤ u k)
    (hrow : ∀ x, size x < h → (∀ y, K x y = if y = x then 1 else 0) ∨
      ((∀ y, 0 < K x y → size y = size x + 1) ∧
        ∑ y, K x y * Real.exp (θ * (Z y - Z x)) ≤ Real.exp (u (size x)))) :
    ∀ (n : ℕ) (x : σ), size x + n ≤ h →
      Pr K n x (fun y => c ≤ Z y) ≤
        Real.exp (-θ * (c - Z x) + ∑ k ∈ Finset.Ico (size x) h, u k) := by
  classical
  have hS0 : ∀ x, 0 ≤ ∑ k ∈ Finset.Ico (size x) h, u k :=
    fun x => Finset.sum_nonneg fun k _ => hu k
  intro n
  induction n with
  | zero =>
    intro x _
    simp only [Pr]
    split_ifs with hc
    · apply Real.one_le_exp
      have := hS0 x
      nlinarith
    · exact (Real.exp_pos _).le
  | succ n ih =>
    intro x hx
    have hxh : size x < h := by omega
    rcases hrow x hxh with hfr | ⟨hmv, hmom⟩
    · have : Pr K (n + 1) x (fun y => c ≤ Z y) = Pr K n x (fun y => c ≤ Z y) := by
        simp only [Pr, hfr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
      rw [this]
      exact ih x (by omega)
    · simp only [Pr]
      set S1 := ∑ k ∈ Finset.Ico (size x + 1) h, u k with hS1
      have hsplit : ∑ k ∈ Finset.Ico (size x) h, u k = u (size x) + S1 := by
        rw [hS1, Finset.sum_eq_sum_Ico_succ_bot hxh]
      have e : ∀ y, K x y * Pr K n y (fun y => c ≤ Z y)
          ≤ Real.exp (-θ * (c - Z x) + S1) * (K x y * Real.exp (θ * (Z y - Z x))) := by
        intro y
        rcases (hK.nonneg x y).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have hy := hmv y h0
          have h1 := mul_le_mul_of_nonneg_left (ih y (by omega)) h0.le
          rw [hy] at h1
          refine h1.trans (le_of_eq ?_)
          have : Real.exp (-θ * (c - Z y) + S1)
              = Real.exp (-θ * (c - Z x) + S1) * Real.exp (θ * (Z y - Z x)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
      calc ∑ y, K x y * Pr K n y (fun y => c ≤ Z y)
          ≤ ∑ y, Real.exp (-θ * (c - Z x) + S1) * (K x y * Real.exp (θ * (Z y - Z x))) :=
            Finset.sum_le_sum fun y _ => e y
        _ = Real.exp (-θ * (c - Z x) + S1) * ∑ y, K x y * Real.exp (θ * (Z y - Z x)) := by
            rw [Finset.mul_sum]
        _ ≤ Real.exp (-θ * (c - Z x) + S1) * Real.exp (u (size x)) :=
            mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, hsplit]; ring_nf

/-- **Freedman's inequality for stopped supermartingales.**  The chain `K` is run from `x₀`
until a state stops being `Good` (or reaches size `N0`).  A bad state of size `j` must be
witnessed by a quantity `q ∈ J` of horizon `H q = j` that has crossed its threshold `c q`.
Before its horizon, each `Z q` is a supermartingale on the good states, with conditional second
moment `≤ v q (size x)` and increments `θ q ΔZ ≤ b q` (one-sided). -/
theorem stopped_freedman {ι : Type*} {K : σ → σ → ℝ} (hK : IsKernel K) (Inv Good : σ → Prop)
    (size : σ → ℕ) (N0 : ℕ) (J : Finset ι) (H : ι → ℕ) (Z : ι → σ → ℝ) (θ c b : ι → ℝ)
    (v : ι → ℕ → ℝ)
    (hInv : ∀ x y, Inv x → 0 < K x y → Inv y)
    (hsize : ∀ x y, Inv x → Good x → size x < N0 → 0 < K x y → size y = size x + 1)
    (hθ : ∀ q ∈ J, 0 ≤ θ q) (hv : ∀ q ∈ J, ∀ k, 0 ≤ v q k)
    (hb0 : ∀ q ∈ J, 0 ≤ b q) (hb1 : ∀ q ∈ J, b q ≤ 1)
    (hmean : ∀ q ∈ J, ∀ x, Inv x → Good x → size x < N0 → size x < H q →
      ∑ y, K x y * (Z q y - Z q x) ≤ 0)
    (hvar : ∀ q ∈ J, ∀ x, Inv x → Good x → size x < N0 → size x < H q →
      ∑ y, K x y * (Z q y - Z q x) ^ 2 ≤ v q (size x))
    (hb : ∀ q ∈ J, ∀ x y, Inv x → Good x → size x < N0 → size x < H q → 0 < K x y →
      θ q * (Z q y - Z q x) ≤ b q)
    (hbad : ∀ y, Inv y → ¬ Good y → size y ≤ N0 → ∃ q ∈ J, H q = size y ∧ c q ≤ Z q y)
    (B : σ → Prop) (T0 : ℕ) (hT : T0 ≤ N0)
    (hB : ∀ y, Inv y → B y → ¬ Good y ∨ size y ≠ T0)
    (n : ℕ) (x0 : σ) (hx0 : Inv x0) (hn : size x0 + n = T0) :
    Pr K n x0 B ≤ ∑ q ∈ J, Real.exp (-θ q * (c q - Z q x0)
      + bk (b q) * θ q ^ 2 * ∑ k ∈ Finset.Ico (size x0) (H q), v q k) := by
  classical
  set G : σ → Prop := fun y => Inv y ∧ Good y ∧ size y < N0 with hG
  have hK' := stopK_isKernel hK G
  have hInv' : ∀ x y, Inv x → 0 < stopK K G x y → Inv y := by
    intro x y hx hxy
    by_cases h : G x
    · rw [stopK_of_G h] at hxy; exact hInv x y hx hxy
    · unfold stopK at hxy
      rw [if_neg h] at hxy
      by_cases hyx : y = x
      · rw [hyx]; exact hx
      · rw [if_neg hyx] at hxy; exact absurd hxy (lt_irrefl _)
  refine (stopped_decomp hK Inv Good size N0 hInv hsize B T0 hT hB n x0 hx0 hn).trans ?_
  set E : ι → ℝ := fun q => Real.exp (-θ q * (c q - Z q x0)
      + bk (b q) * θ q ^ 2 * ∑ k ∈ Finset.Ico (size x0) (H q), v q k) with hE
  have hstepj : ∀ j ∈ Finset.range (n + 1),
      Pr (stopK K G) j x0 (fun y => ¬ Good y ∧ size y = size x0 + j)
        ≤ ∑ q ∈ J, if H q = size x0 + j then E q else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    calc Pr (stopK K G) j x0 (fun y => ¬ Good y ∧ size y = size x0 + j)
        ≤ Pr (stopK K G) j x0
            (fun y => ∃ q ∈ J.filter (fun q => H q = size x0 + j), c q ≤ Z q y) := by
          refine Pr_mono_inv hK' Inv hInv' _ _ ?_ j x0 hx0
          intro y hy ⟨hg, hs⟩
          obtain ⟨q, hq, hH, hc⟩ := hbad y hy hg (by omega)
          exact ⟨q, Finset.mem_filter.mpr ⟨hq, by omega⟩, hc⟩
      _ ≤ ∑ q ∈ J.filter (fun q => H q = size x0 + j),
            Pr (stopK K G) j x0 (fun y => c q ≤ Z q y) :=
          Pr_union hK' _ (fun q y => c q ≤ Z q y) j x0
      _ ≤ _ := by
          refine Finset.sum_le_sum fun q hq' => ?_
          obtain ⟨hq, hHq⟩ := Finset.mem_filter.mp hq'
          have hu : ∀ k, 0 ≤ bk (b q) * θ q ^ 2 * v q k := fun k =>
            mul_nonneg (mul_nonneg (bk_nonneg (hb0 q hq)) (sq_nonneg _)) (hv q hq k)
          have h1 := tail_u hK' size (H q) (Z q) (θ q) (c q)
            (fun k => bk (b q) * θ q ^ 2 * v q k) (hθ q hq) hu ?_ j x0 (by omega)
          · refine h1.trans (le_of_eq ?_)
            rw [hE]
            congr 2
            rw [Finset.mul_sum]
          · intro x hxH
            by_cases hx : G x
            · right
              refine ⟨fun y hy => ?_, ?_⟩
              · rw [stopK_of_G hx] at hy
                exact hsize x y hx.1 hx.2.1 hx.2.2 hy
              · refine bern_step_K hK' x (fun y => Z q y - Z q x) (θ q) (v q (size x)) (b q)
                  (hθ q hq) (hb0 q hq) (hb1 q hq) ?_ ?_ ?_
                · simp only [stopK_of_G hx]; exact hmean q hq x hx.1 hx.2.1 hx.2.2 hxH
                · simp only [stopK_of_G hx]; exact hvar q hq x hx.1 hx.2.1 hx.2.2 hxH
                · intro y hy
                  rw [stopK_of_G hx] at hy
                  exact hb q hq x y hx.1 hx.2.1 hx.2.2 hxH hy
            · left
              intro y; unfold stopK; rw [if_neg hx]
  refine (Finset.sum_le_sum hstepj).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hE0 : 0 ≤ E q := (Real.exp_pos _).le
  have hc : ((Finset.range (n + 1)).filter (fun j => H q = size x0 + j)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    omega
  have hc' : (((Finset.range (n + 1)).filter (fun j => H q = size x0 + j)).card : ℝ) ≤ 1 := by
    exact_mod_cast hc
  nlinarith

end Tail

end OverfullExplicit.Palette.Freedman
