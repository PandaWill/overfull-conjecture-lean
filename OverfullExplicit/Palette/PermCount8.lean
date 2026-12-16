import OverfullExplicit.Palette.PermCount

/-!
# Flow absorber, part PC (Hall8): two sharper binomial estimates

Both follow from `1 − z ≤ e^{−z}` factor by factor.

* (W1) `choose_mul_pow_le`: `C(n,k) k^k ≤ n^k exp(k − k(k−1)/(2n))`, i.e.
  `C(n,k) ≤ (en/k)^k e^{−k(k−1)/(2n)}` (with `k! ≥ (k/e)^k`);
* (W2) `choose_ratio_le`: `C(m,t)/C(M,t) ≤ (m/M)^t exp(−(1/m − 1/M) t(t−1)/2)` for `1 ≤ m ≤ M`
  (from `(1−a)/(1−b) ≤ 1 − (a−b)` for `b ≤ a < 1`).
-/

namespace OverfullExplicit.Palette.PermCount8

open Finset Real

/-- `1 − z ≤ e^{−z}` -/
lemma one_sub_le_exp_neg (z : ℝ) : 1 - z ≤ exp (-z) := by
  have := add_one_le_exp (-z); linarith

/-- `(1 − z)^n ≤ e^{−nz}` for `z ≤ 1` -/
lemma one_sub_pow_le (z : ℝ) (hz : z ≤ 1) (n : ℕ) : (1 - z) ^ n ≤ exp (-(n * z)) := by
  rw [show -((n : ℝ) * z) = n * (-z) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg z) n

/-- the descending factorial: `n(n−1)⋯(n−k+1) ≤ n^k exp(−k(k−1)/(2n))` -/
lemma descFactorial_le (n k : ℕ) (hn : 1 ≤ n) :
    (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k * exp (-((k : ℝ) * (k - 1) / (2 * n))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    have hstep : ((n - k : ℕ) : ℝ) ≤ n * exp (-((k : ℝ) / n)) := by
      rcases le_or_gt n k with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero]; positivity
      · rw [Nat.cast_sub h.le]
        have := one_sub_le_exp_neg ((k : ℝ) / n)
        have e : (n : ℝ) - k = n * (1 - k / n) := by field_simp
        rw [e]; exact mul_le_mul_of_nonneg_left this hnR.le
    push_cast
    calc ((n - k : ℕ) : ℝ) * (n.descFactorial k : ℝ)
        ≤ (n * exp (-((k : ℝ) / n))) * ((n : ℝ) ^ k * exp (-((k : ℝ) * (k - 1) / (2 * n)))) :=
          mul_le_mul hstep ih (by positivity) (by positivity)
      _ = (n : ℝ) ^ (k + 1) * exp (-(((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / (2 * n))) := by
          rw [show -(((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / (2 * n)) =
            -((k : ℝ) / n) + -((k : ℝ) * (k - 1) / (2 * n)) by field_simp; ring, exp_add, pow_succ]
          ring

/-- `k^k ≤ e^k k!` -/
lemma pow_le_exp_mul_factorial (k : ℕ) : (k : ℝ) ^ k ≤ exp k * k.factorial := by
  have h2 := pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rwa [div_le_iff₀ hf] at h2

/-- **(W1)** `C(n,k) k^k ≤ n^k exp(k − k(k−1)/(2n))` -/
lemma choose_mul_pow_le (n k : ℕ) (hn : 1 ≤ n) :
    (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (n : ℝ) ^ k * exp (k - (k : ℝ) * (k - 1) / (2 * n)) := by
  have hd := descFactorial_le n k hn
  have hfd : (n.descFactorial k : ℝ) = k.factorial * n.choose k := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  have hk := pow_le_exp_mul_factorial k
  calc (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (n.choose k : ℝ) * (exp k * k.factorial) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
    _ = exp k * (n.descFactorial k : ℝ) := by rw [hfd]; ring
    _ ≤ exp k * ((n : ℝ) ^ k * exp (-((k : ℝ) * (k - 1) / (2 * n)))) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (n : ℝ) ^ k * exp (k - (k : ℝ) * (k - 1) / (2 * n)) := by
        rw [show (k : ℝ) - (k : ℝ) * (k - 1) / (2 * n) = k + -((k : ℝ) * (k - 1) / (2 * n)) by ring,
          exp_add]; ring

/-- the descending-factorial ratio, multiplied out -/
lemma descFactorial_ratio (m M t : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M) :
    (m.descFactorial t : ℝ) * (M : ℝ) ^ t ≤
      (M.descFactorial t : ℝ) * (m : ℝ) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2))) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hMR : (0 : ℝ) < M := by exact_mod_cast (le_trans hm hmM)
  have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hstep : ((m - k : ℕ) : ℝ) * M ≤ ((M - k : ℕ) : ℝ) * m * exp (-((1 / (m : ℝ) - 1 / M) * k)) := by
      rcases le_or_gt m k with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero, zero_mul]; positivity
      · have hkM : k < M := lt_of_lt_of_le h hmM
        rw [Nat.cast_sub h.le, Nat.cast_sub hkM.le]
        set a : ℝ := k / m
        set b : ℝ := k / M
        have hk0 : (0 : ℝ) ≤ k := by positivity
        have hba : b ≤ a := div_le_div_of_nonneg_left hk0 hmR hmM'
        have hb0 : 0 ≤ b := by positivity
        have hb1 : b ≤ 1 := by
          rw [div_le_one hMR]; exact_mod_cast hkM.le
        have hab : (1 / (m : ℝ) - 1 / M) * k = a - b := by simp only [a, b]; field_simp
        rw [hab]
        have h1 := one_sub_le_exp_neg (a - b)
        have h2 : 1 - a ≤ (1 - b) * (1 - (a - b)) := by nlinarith
        have h3 : 1 - a ≤ (1 - b) * exp (-(a - b)) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
        have ea : (m : ℝ) - k = m * (1 - a) := by simp only [a]; field_simp
        have eb : (M : ℝ) - k = M * (1 - b) := by simp only [b]; field_simp
        rw [ea, eb]
        calc (m : ℝ) * (1 - a) * M = m * M * (1 - a) := by ring
          _ ≤ m * M * ((1 - b) * exp (-(a - b))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = M * (1 - b) * m * exp (-(a - b)) := by ring
    push_cast
    have hnn : (0 : ℝ) ≤ (m.descFactorial k : ℝ) * (M : ℝ) ^ k := by positivity
    calc ((m - k : ℕ) : ℝ) * (m.descFactorial k : ℝ) * (M : ℝ) ^ (k + 1)
        = (((m - k : ℕ) : ℝ) * M) * ((m.descFactorial k : ℝ) * (M : ℝ) ^ k) := by ring
      _ ≤ (((M - k : ℕ) : ℝ) * m * exp (-((1 / (m : ℝ) - 1 / M) * k))) *
            ((M.descFactorial k : ℝ) * (m : ℝ) ^ k *
              exp (-((1 / (m : ℝ) - 1 / M) * ((k : ℝ) * (k - 1) / 2)))) :=
          mul_le_mul hstep ih hnn (by positivity)
      _ = ((M - k : ℕ) : ℝ) * (M.descFactorial k : ℝ) * (m : ℝ) ^ (k + 1) *
            exp (-((1 / (m : ℝ) - 1 / M) * (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2))) := by
          rw [show -((1 / (m : ℝ) - 1 / M) * (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2)) =
            -((1 / (m : ℝ) - 1 / M) * k) + -((1 / (m : ℝ) - 1 / M) * ((k : ℝ) * (k - 1) / 2)) by ring,
            exp_add, pow_succ]
          ring

/-- **(W2), multiplied out**: `C(m,t) M^t ≤ C(M,t) m^t exp(−(1/m − 1/M) t(t−1)/2)` -/
lemma choose_mul_pow_ratio (m M t : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M) :
    (m.choose t : ℝ) * (M : ℝ) ^ t ≤
      (M.choose t : ℝ) * (m : ℝ) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2))) := by
  have h := descFactorial_ratio m M t hm hmM
  have e1 : (m.descFactorial t : ℝ) = t.factorial * m.choose t := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m t
  have e2 : (M.descFactorial t : ℝ) = t.factorial * M.choose t := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M t
  rw [e1, e2] at h
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have h' : (t.factorial : ℝ) * ((m.choose t : ℝ) * (M : ℝ) ^ t) ≤ (t.factorial : ℝ) *
      ((M.choose t : ℝ) * (m : ℝ) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2)))) := by
    calc _ = (t.factorial : ℝ) * (m.choose t : ℝ) * (M : ℝ) ^ t := by ring
      _ ≤ _ := h
      _ = _ := by ring
  exact le_of_mul_le_mul_left h' hf

/-- **(W2)** `C(m,t)/C(M,t) ≤ (m/M)^t exp(−(1/m − 1/M) t(t−1)/2)` for `1 ≤ m ≤ M` -/
lemma choose_ratio_le (m M t : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M) :
    (m.choose t : ℝ) / M.choose t ≤
      ((m : ℝ) / M) ^ t * exp (-((1 / (m : ℝ) - 1 / M) * ((t : ℝ) * (t - 1) / 2))) := by
  rcases le_or_gt t M with htM | htM
  · have hC : (0 : ℝ) < M.choose t := by exact_mod_cast Nat.choose_pos htM
    have hMR : (0 : ℝ) < M := by exact_mod_cast (le_trans hm hmM)
    have h := choose_mul_pow_ratio m M t hm hmM
    rw [div_le_iff₀ hC, div_pow]
    have hMt : (0 : ℝ) < (M : ℝ) ^ t := by positivity
    rw [← mul_le_mul_iff_of_pos_right hMt]
    calc (m.choose t : ℝ) * (M : ℝ) ^ t ≤ _ := h
      _ = _ := by field_simp
  · rw [Nat.choose_eq_zero_of_lt htM]
    simp only [Nat.cast_zero, div_zero]
    positivity

end OverfullExplicit.Palette.PermCount8
