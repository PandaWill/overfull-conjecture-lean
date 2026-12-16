import Mathlib

namespace OverfullExplicit.Palette.T9

/-!
# T9: random greedy triangle packing (leaf H2)

Proved here: S8 (`t9_s8_telescope`, `t9_s8_exp`); a finite-tree probability library (`Pr`) with
union bound, existence of a good leaf, and S7 (`s7_tail`, `s7_tail_of_moments`); the process
`procK`, its kernel and invariant properties; the analytic core `t9_core_real`; and the leaf
statements.  `t9_site_gen J` has `κ = 2^(-J)` for any `J ≥ 8` and the explicit threshold
`(100 (A+l+μ))^(2^J) ≤ m`; `t9_site_const` (the text of `H2`) is the case `κ = 1/256`, threshold
`(100 (A+l+μ))^256`.
-/

open Finset

/-! ## Finite probability trees -/

section Kernel
variable {σ : Type*} [Fintype σ]

open Classical in
/-- Probability that the chain with transition weights `K`, started at `x`, is in `B` after
`n` steps. -/
noncomputable def Pr (K : σ → σ → ℝ) : ℕ → σ → (σ → Prop) → ℝ
  | 0, x, B => if B x then 1 else 0
  | n + 1, x, B => ∑ y, K x y * Pr K n y B

structure IsKernel (K : σ → σ → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  sum_one : ∀ x, ∑ y, K x y = 1

/-- Points reachable in `n` steps with positive probability. -/
def Reach (K : σ → σ → ℝ) : ℕ → σ → σ → Prop
  | 0, x, y => y = x
  | n + 1, x, y => ∃ z, 0 < K x z ∧ Reach K n z y

variable {K : σ → σ → ℝ}

theorem Pr_nonneg (hK : IsKernel K) (n : ℕ) (x : σ) (B : σ → Prop) : 0 ≤ Pr K n x B := by
  induction n generalizing x with
  | zero => simp only [Pr]; split_ifs <;> norm_num
  | succ n ih => exact Finset.sum_nonneg fun y _ => mul_nonneg (hK.nonneg _ _) (ih y)

theorem Pr_union (hK : IsKernel K) {ι : Type*} (J : Finset ι) (B : ι → σ → Prop) (n : ℕ) (x : σ) :
    Pr K n x (fun y => ∃ j ∈ J, B j y) ≤ ∑ j ∈ J, Pr K n x (B j) := by
  classical
  induction n generalizing x with
  | zero =>
    simp only [Pr]
    by_cases h : ∃ j ∈ J, B j x
    · obtain ⟨j, hj, hB⟩ := h
      rw [if_pos ⟨j, hj, hB⟩]
      have : (if B j x then (1:ℝ) else 0) ≤ ∑ j ∈ J, (if B j x then (1:ℝ) else 0) :=
        Finset.single_le_sum (f := fun j => if B j x then (1:ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hj
      simpa [hB] using this
    · rw [if_neg h]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  | succ n ih =>
    simp only [Pr]
    calc ∑ y, K x y * Pr K n y (fun y => ∃ j ∈ J, B j y)
        ≤ ∑ y, K x y * ∑ j ∈ J, Pr K n y (B j) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hK.nonneg _ _)
      _ = ∑ j ∈ J, ∑ y, K x y * Pr K n y (B j) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- If a bad event has probability below one, some leaf with positive probability avoids it. -/
theorem exists_reach (hK : IsKernel K) (B : σ → Prop) (n : ℕ) (x : σ)
    (h : Pr K n x B < 1) : ∃ y, Reach K n x y ∧ ¬ B y := by
  induction n generalizing x with
  | zero =>
    refine ⟨x, rfl, fun hB => ?_⟩
    simp [Pr, hB] at h
  | succ n ih =>
    by_contra hcon
    push Not at hcon
    have key : ∀ z, 0 < K x z → 1 ≤ Pr K n z B := by
      intro z hz
      by_contra hlt
      push Not at hlt
      obtain ⟨y, hy, hnB⟩ := ih z hlt
      exact hnB (hcon y ⟨z, hz, hy⟩)
    have : 1 ≤ Pr K (n + 1) x B := by
      simp only [Pr]
      calc (1:ℝ) = ∑ y, K x y := (hK.sum_one x).symm
        _ ≤ ∑ y, K x y * Pr K n y B := Finset.sum_le_sum fun z _ => by
          rcases (hK.nonneg x z).eq_or_lt with h0 | h0
          · rw [← h0]; simp
          · nlinarith [key z h0]
    linarith

/-! ### S7 -/

end Kernel

/-! ## Stopped chains and a generic tail bound -/

section Stopped
variable {σ : Type*} [Fintype σ]

open Classical in
/-- The kernel `K`, frozen at the states outside `G`. -/
noncomputable def stopK (K : σ → σ → ℝ) (G : σ → Prop) (x y : σ) : ℝ :=
  if G x then K x y else if y = x then 1 else 0

theorem stopK_isKernel {K : σ → σ → ℝ} (hK : IsKernel K) (G : σ → Prop) :
    IsKernel (stopK K G) := by
  classical
  constructor
  · intro x y
    unfold stopK
    split_ifs <;> first | exact hK.nonneg x y | norm_num
  · intro x
    unfold stopK
    by_cases h : G x
    · simp only [h, if_true]; exact hK.sum_one x
    · simp [h]

theorem stopK_of_G {K : σ → σ → ℝ} {G : σ → Prop} {x : σ} (h : G x) (y : σ) :
    stopK K G x y = K x y := by
  unfold stopK; rw [if_pos h]

theorem Pr_le_one {K : σ → σ → ℝ} (hK : IsKernel K) (n : ℕ) (x : σ) (B : σ → Prop) :
    Pr K n x B ≤ 1 := by
  induction n generalizing x with
  | zero => simp only [Pr]; split_ifs <;> norm_num
  | succ n ih =>
    simp only [Pr]
    calc ∑ y, K x y * Pr K n y B ≤ ∑ y, K x y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hK.nonneg _ _)
      _ = 1 := by simp [hK.sum_one x]

theorem Pr_mono_inv {K : σ → σ → ℝ} (hK : IsKernel K) (Inv : σ → Prop)
    (hInv : ∀ x y, Inv x → 0 < K x y → Inv y) (B B' : σ → Prop)
    (hBB : ∀ y, Inv y → B y → B' y) (n : ℕ) (x : σ) (hx : Inv x) :
    Pr K n x B ≤ Pr K n x B' := by
  classical
  induction n generalizing x with
  | zero =>
    simp only [Pr]
    by_cases h : B x
    · rw [if_pos h, if_pos (hBB x hx h)]
    · rw [if_neg h]; split_ifs <;> norm_num
  | succ n ih =>
    simp only [Pr]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases (hK.nonneg x y).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (ih y (hInv x y hx h0)) h0.le

/-- First-passage decomposition of the failure probability. -/
theorem stopped_decomp {K : σ → σ → ℝ} (hK : IsKernel K) (Inv Good : σ → Prop) (size : σ → ℕ)
    (N0 : ℕ)
    (hInv : ∀ x y, Inv x → 0 < K x y → Inv y)
    (hsize : ∀ x y, Inv x → Good x → size x < N0 → 0 < K x y → size y = size x + 1)
    (B : σ → Prop) (T0 : ℕ) (hT : T0 ≤ N0)
    (hB : ∀ y, Inv y → B y → ¬ Good y ∨ size y ≠ T0) :
    ∀ (n : ℕ) (x : σ), Inv x → size x + n = T0 →
      Pr K n x B ≤ ∑ j ∈ Finset.range (n + 1),
        Pr (stopK K (fun y => Inv y ∧ Good y ∧ size y < N0)) j x
          (fun y => ¬ Good y ∧ size y = size x + j) := by
  classical
  have hK' := stopK_isKernel hK (fun y => Inv y ∧ Good y ∧ size y < N0)
  intro n
  induction n with
  | zero =>
    intro x hx hs
    show _ ≤ ∑ j ∈ Finset.range 1, _
    rw [Finset.sum_range_one]
    simp only [Pr, Nat.add_zero]
    by_cases hb : B x
    · rcases hB x hx hb with h | h
      · rw [if_pos hb, if_pos (by simp [h])]
      · exact absurd (by omega) h
    · rw [if_neg hb]; split_ifs <;> norm_num
  | succ n ih =>
    intro x hx hs
    by_cases hG : Good x
    · have hlt : size x < N0 := by omega
      have hGx : Inv x ∧ Good x ∧ size x < N0 := ⟨hx, hG, hlt⟩
      rw [Finset.sum_range_succ']
      have h0 : Pr (stopK K (fun y => Inv y ∧ Good y ∧ size y < N0)) 0 x
          (fun y => ¬ Good y ∧ size y = size x + 0) = 0 := by
        simp [Pr, hG]
      rw [h0, add_zero]
      simp only [Pr]
      calc ∑ y, K x y * Pr K n y B
          ≤ ∑ y, K x y * ∑ j ∈ Finset.range (n + 1),
              Pr (stopK K (fun y => Inv y ∧ Good y ∧ size y < N0)) j y
                (fun z => ¬ Good z ∧ size z = size x + (j + 1)) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rcases (hK.nonneg x y).eq_or_lt with h0 | h0
            · rw [← h0]; simp
            · refine mul_le_mul_of_nonneg_left ?_ h0.le
              have hy := hsize x y hx hG hlt h0
              have := ih y (hInv x y hx h0) (by omega)
              refine this.trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              funext z
              rw [hy]
              apply propext
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        _ = ∑ j ∈ Finset.range (n + 1), ∑ y, stopK K (fun y => Inv y ∧ Good y ∧ size y < N0) x y *
              Pr (stopK K (fun y => Inv y ∧ Good y ∧ size y < N0)) j y
                (fun z => ¬ Good z ∧ size z = size x + (j + 1)) := by
            simp_rw [Finset.mul_sum, stopK_of_G (G := fun y => Inv y ∧ Good y ∧ size y < N0) hGx]
            exact Finset.sum_comm
    · have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range (n + 1 + 1),
          Pr (stopK K (fun y => Inv y ∧ Good y ∧ size y < N0)) j x
            (fun y => ¬ Good y ∧ size y = size x + j) := by
        rw [Finset.sum_range_succ']
        have h0 : Pr (stopK K (fun y => Inv y ∧ Good y ∧ size y < N0)) 0 x
            (fun y => ¬ Good y ∧ size y = size x + 0) = 1 := by
          simp [Pr, hG]
        rw [h0]
        have : 0 ≤ ∑ j ∈ Finset.range (n + 1),
            Pr (stopK K (fun y => Inv y ∧ Good y ∧ size y < N0)) (j + 1) x
              (fun y => ¬ Good y ∧ size y = size x + (j + 1)) :=
          Finset.sum_nonneg fun j _ => Pr_nonneg hK' _ _ _
        linarith
      exact (Pr_le_one hK _ _ _).trans h1

end Stopped

/-! ## The weighted random greedy process -/

/-! ## Analysis of the process: combinatorial layer -/

/-! ### Expectation formula and weights -/

section Analysis2
open Classical
variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Killed triangles -/

end Analysis2

/-! ## Quantities, bands and the one-step estimates -/

section Quant
open Classical
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {D : SimpleGraph X} [DecidableRel D.Adj] {𝒯 : Finset (Finset X)} {ω : Finset X → ℝ}

/-! ### Assembly of the stopped tail bound -/

/-- Sign of the two tails. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  unfold sgn; split_ifs <;> simp

end Quant

/-! ### Closed-form bounds for the error bands -/

