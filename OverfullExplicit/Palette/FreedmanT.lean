import OverfullExplicit.Palette.Freedman

/-!
# Freedman at a single horizon

`Freedman.stopped_freedman` splits the failure event by the failure time, so its union runs over
(quantity, time) pairs.  On the stopped kernel a bad state is frozen, so the state after the last
step is either good or bad, and a bad state is witnessed by some quantity over its threshold.
One horizon `T` therefore suffices, and the union runs over the quantities only.

* `stopped_freedman_T`: `Pr (stopK K G) n x₀ (¬ Good) ≤ ∑_q exp(-θ_q (c_q - Z_q x₀) +
  bk(b_q) θ_q² ∑_{k ∈ [size x₀, T)} v_q k)`, `G = Inv ∧ Good ∧ size < T`.
* `stopK_reach`: what a reachable state of the stopped kernel looks like.
* `exists_good_T`: if the bound is `< 1`, some state of size `T` is good (and invariant).
-/

namespace OverfullExplicit.Palette.FreedmanT

open Finset OverfullExplicit.Palette.T9 OverfullExplicit.Palette.Freedman

section Tail
variable {σ : Type*} [Fintype σ]

lemma stopK_inv {K : σ → σ → ℝ} (Inv G : σ → Prop) (hInv : ∀ x y, Inv x → 0 < K x y → Inv y) :
    ∀ x y, Inv x → 0 < stopK K G x y → Inv y := by
  classical
  intro x y hx hxy
  by_cases h : G x
  · rw [stopK_of_G h] at hxy; exact hInv x y hx hxy
  · unfold stopK at hxy
    rw [if_neg h] at hxy
    by_cases hyx : y = x
    · rw [hyx]; exact hx
    · rw [if_neg hyx] at hxy; exact absurd hxy (lt_irrefl _)

/-- **Freedman's inequality for a stopped chain at one horizon.** -/
theorem stopped_freedman_T {ι : Type*} {K : σ → σ → ℝ} (hK : IsKernel K) (Inv Good : σ → Prop)
    (size : σ → ℕ) (T : ℕ) (J : Finset ι) (Z : ι → σ → ℝ) (θ c b : ι → ℝ)
    (v : ι → ℕ → ℝ)
    (hInv : ∀ x y, Inv x → 0 < K x y → Inv y)
    (hsize : ∀ x y, Inv x → Good x → size x < T → 0 < K x y → size y = size x + 1)
    (hθ : ∀ q ∈ J, 0 ≤ θ q) (hv : ∀ q ∈ J, ∀ k, 0 ≤ v q k)
    (hb0 : ∀ q ∈ J, 0 ≤ b q) (hb1 : ∀ q ∈ J, b q ≤ 1)
    (hmean : ∀ q ∈ J, ∀ x, Inv x → Good x → size x < T →
      ∑ y, K x y * (Z q y - Z q x) ≤ 0)
    (hvar : ∀ q ∈ J, ∀ x, Inv x → Good x → size x < T →
      ∑ y, K x y * (Z q y - Z q x) ^ 2 ≤ v q (size x))
    (hb : ∀ q ∈ J, ∀ x y, Inv x → Good x → size x < T → 0 < K x y →
      θ q * (Z q y - Z q x) ≤ b q)
    (hbad : ∀ y, Inv y → ¬ Good y → ∃ q ∈ J, c q ≤ Z q y)
    (n : ℕ) (x0 : σ) (hx0 : Inv x0) (hn : size x0 + n ≤ T) :
    Pr (stopK K (fun y => Inv y ∧ Good y ∧ size y < T)) n x0 (fun y => ¬ Good y) ≤
      ∑ q ∈ J, Real.exp (-θ q * (c q - Z q x0)
        + bk (b q) * θ q ^ 2 * ∑ k ∈ Finset.Ico (size x0) T, v q k) := by
  classical
  set G : σ → Prop := fun y => Inv y ∧ Good y ∧ size y < T with hG
  have hK' := stopK_isKernel hK G
  have hInv' := stopK_inv (K := K) Inv G hInv
  calc Pr (stopK K G) n x0 (fun y => ¬ Good y)
      ≤ Pr (stopK K G) n x0 (fun y => ∃ q ∈ J, c q ≤ Z q y) :=
        Pr_mono_inv hK' Inv hInv' _ _ (fun y hy hg => hbad y hy hg) n x0 hx0
    _ ≤ ∑ q ∈ J, Pr (stopK K G) n x0 (fun y => c q ≤ Z q y) :=
        Pr_union hK' J (fun q y => c q ≤ Z q y) n x0
    _ ≤ _ := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hu : ∀ k, 0 ≤ bk (b q) * θ q ^ 2 * v q k := fun k =>
          mul_nonneg (mul_nonneg (bk_nonneg (hb0 q hq)) (sq_nonneg _)) (hv q hq k)
        have h1 := tail_u hK' size T (Z q) (θ q) (c q)
          (fun k => bk (b q) * θ q ^ 2 * v q k) (hθ q hq) hu ?_ n x0 hn
        · refine h1.trans (le_of_eq ?_)
          congr 2
          rw [Finset.mul_sum]
        · intro x hxT
          by_cases hx : G x
          · right
            refine ⟨fun y hy => ?_, ?_⟩
            · rw [stopK_of_G hx] at hy
              exact hsize x y hx.1 hx.2.1 hx.2.2 hy
            · refine bern_step_K hK' x (fun y => Z q y - Z q x) (θ q) (v q (size x)) (b q)
                (hθ q hq) (hb0 q hq) (hb1 q hq) ?_ ?_ ?_
              · simp only [stopK_of_G hx]; exact hmean q hq x hx.1 hx.2.1 hx.2.2
              · simp only [stopK_of_G hx]; exact hvar q hq x hx.1 hx.2.1 hx.2.2
              · intro y hy
                rw [stopK_of_G hx] at hy
                exact hb q hq x y hx.1 hx.2.1 hx.2.2 hy
          · left
            intro y; unfold stopK; rw [if_neg hx]

/-- A frozen state stays put. -/
lemma stopK_frozen {K : σ → σ → ℝ} {G : σ → Prop} {x : σ} (hx : ¬ G x) :
    ∀ n y, Reach (stopK K G) n x y → y = x := by
  classical
  intro n
  induction n with
  | zero => intro y h; exact h
  | succ n ih =>
    intro y h
    obtain ⟨z, hz, hzy⟩ := h
    unfold stopK at hz
    rw [if_neg hx] at hz
    by_cases hzx : z = x
    · subst hzx; exact ih y hzy
    · rw [if_neg hzx] at hz; exact absurd hz (lt_irrefl _)

/-- Reachable states of the stopped kernel keep the invariant, and either moved at every step
or are frozen. -/
lemma stopK_reach {K : σ → σ → ℝ} (Inv Good : σ → Prop) (size : σ → ℕ) (T : ℕ)
    (hInv : ∀ x y, Inv x → 0 < K x y → Inv y)
    (hsize : ∀ x y, Inv x → Good x → size x < T → 0 < K x y → size y = size x + 1) :
    ∀ n x y, Reach (stopK K (fun y => Inv y ∧ Good y ∧ size y < T)) n x y → Inv x →
      Inv y ∧ size y ≤ size x + n ∧
        (size y = size x + n ∨ ¬ (Inv y ∧ Good y ∧ size y < T)) := by
  classical
  intro n
  induction n with
  | zero => intro x y h hx; cases h; exact ⟨hx, by omega, Or.inl rfl⟩
  | succ n ih =>
    intro x y h hx
    obtain ⟨z, hz, hzy⟩ := h
    by_cases hG : Inv x ∧ Good x ∧ size x < T
    · rw [stopK_of_G (G := fun y => Inv y ∧ Good y ∧ size y < T) hG] at hz
      have hzs := hsize x z hG.1 hG.2.1 hG.2.2 hz
      obtain ⟨h1, h2, h3⟩ := ih z y hzy (hInv x z hx hz)
      refine ⟨h1, by omega, ?_⟩
      rcases h3 with h3 | h3
      · left; omega
      · right; exact h3
    · have hzx : z = x := by
        unfold stopK at hz
        rw [if_neg hG] at hz
        by_contra hne
        rw [if_neg hne] at hz; exact lt_irrefl _ hz
      subst hzx
      have hyx := stopK_frozen (G := fun y => Inv y ∧ Good y ∧ size y < T) hG n y hzy
      subst hyx
      exact ⟨hx, by omega, Or.inr hG⟩

/-- **A good state at the horizon** when the single-horizon Freedman bound is `< 1`. -/
theorem exists_good_T {ι : Type*} {K : σ → σ → ℝ} (hK : IsKernel K) (Inv Good : σ → Prop)
    (size : σ → ℕ) (T : ℕ) (J : Finset ι) (Z : ι → σ → ℝ) (θ c b : ι → ℝ)
    (v : ι → ℕ → ℝ)
    (hInv : ∀ x y, Inv x → 0 < K x y → Inv y)
    (hsize : ∀ x y, Inv x → Good x → size x < T → 0 < K x y → size y = size x + 1)
    (hθ : ∀ q ∈ J, 0 ≤ θ q) (hv : ∀ q ∈ J, ∀ k, 0 ≤ v q k)
    (hb0 : ∀ q ∈ J, 0 ≤ b q) (hb1 : ∀ q ∈ J, b q ≤ 1)
    (hmean : ∀ q ∈ J, ∀ x, Inv x → Good x → size x < T →
      ∑ y, K x y * (Z q y - Z q x) ≤ 0)
    (hvar : ∀ q ∈ J, ∀ x, Inv x → Good x → size x < T →
      ∑ y, K x y * (Z q y - Z q x) ^ 2 ≤ v q (size x))
    (hb : ∀ q ∈ J, ∀ x y, Inv x → Good x → size x < T → 0 < K x y →
      θ q * (Z q y - Z q x) ≤ b q)
    (hbad : ∀ y, Inv y → ¬ Good y → ∃ q ∈ J, c q ≤ Z q y)
    (x0 : σ) (hx0 : Inv x0) (hs0 : size x0 ≤ T)
    (hlt : ∑ q ∈ J, Real.exp (-θ q * (c q - Z q x0)
        + bk (b q) * θ q ^ 2 * ∑ k ∈ Finset.Ico (size x0) T, v q k) < 1) :
    ∃ y, Inv y ∧ Good y ∧ size y = T := by
  classical
  set G : σ → Prop := fun y => Inv y ∧ Good y ∧ size y < T with hG
  have hPr := stopped_freedman_T hK Inv Good size T J Z θ c b v hInv hsize hθ hv hb0 hb1 hmean
    hvar hb hbad (T - size x0) x0 hx0 (by omega)
  obtain ⟨y, hy, hgy⟩ := exists_reach (stopK_isKernel hK G) (fun y => ¬ Good y) (T - size x0) x0
    (lt_of_le_of_lt hPr hlt)
  have hgy' : Good y := not_not.mp hgy
  obtain ⟨h1, h2, h3⟩ := stopK_reach Inv Good size T hInv hsize (T - size x0) x0 y hy hx0
  refine ⟨y, h1, hgy', ?_⟩
  rcases h3 with h3 | h3
  · omega
  · have : ¬ size y < T := fun h => h3 ⟨h1, hgy', h⟩
    omega

end Tail

end OverfullExplicit.Palette.FreedmanT
