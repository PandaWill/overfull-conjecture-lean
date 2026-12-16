/-
Fourth-power Cao-Chen, part 1: the reciprocal-payment
framework and the lower-middle class.

Part of the Cao-Chen formalisation of this project (bespoke code, Apache-2.0 compatible).
-/
import OverfullExplicit.CaoChen.Low

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# Reciprocal payments and the lower middle (section 2)

For a cutoff `q`, every vertex `z` pays `1 / l_q(z)` to each of its `l_q(z)` low neighbours
(neighbours of degree `< q`), so it pays at most `1` in total. `income G q x` is what `x`
receives. If every vertex of a set `X` of `q`-low vertices receives at least `1/ρ`, then
`|X| ≤ ρ n` (`card_le_of_income`).

`lm_income`: with the cutoff `Δ/2`, every `x` with `d(x) ≤ Δ/4` and `ρ³ d(x) ≥ 3ρ + 5`
receives at least `1/ρ` (from `card_Sel_eq`, `sum_cost_Sel_le`, `lm9_arith` and Cauchy).
-/

namespace Caochen.Q4

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The reciprocal income of `x` for the cutoff `q`. -/
noncomputable def income (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (x : V) : ℝ :=
  ∑ z ∈ G.neighborFinset x, 1 / (#(lowNbrs G q z) : ℝ)

/-- A subset of the neighbourhood gives a lower bound for the income. -/
theorem income_ge_sum (q : ℝ) {x : V} (S : Finset V) (hS : ∀ z ∈ S, G.Adj x z) :
    ∑ z ∈ S, 1 / (#(lowNbrs G q z) : ℝ) ≤ income G q x := by
  refine sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_neighborFinset _ _ _).2 (hS z hz))
    fun _ _ _ => by positivity

/-- **The reciprocal-payment count.** If every vertex of `X` is `q`-low and receives at least
`1/ρ`, then `|X| ≤ ρ n`. -/
theorem card_le_of_income {q ρ : ℝ} (hρ : 0 < ρ) (X : Finset V)
    (hX : ∀ x ∈ X, (G.degree x : ℝ) < q) (hinc : ∀ x ∈ X, 1 / ρ ≤ income G q x) :
    (#X : ℝ) ≤ ρ * Fintype.card V := by
  classical
  set l : V → ℝ := fun z => (#(lowNbrs G q z) : ℝ)
  have hsum : ∑ x ∈ X, income G q x =
      ∑ z, (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) / l z := by
    have h1 : ∀ x, income G q x = ∑ z, if G.Adj x z then 1 / l z else 0 := by
      intro x
      rw [income, ← sum_filter]
      congr 1; ext z; simp
    simp only [h1]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_one_div]
    have : X.filter (fun x => G.Adj x z) = (G.neighborFinset z).filter fun x => x ∈ X := by
      ext x; simp [G.adj_comm, and_comm]
    rw [this]; ring
  have hle : ∀ z, (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) / l z ≤ 1 := by
    intro z
    have hsub : (G.neighborFinset z).filter (fun x => x ∈ X) ⊆ lowNbrs G q z := by
      intro x hx
      rw [mem_filter, mem_neighborFinset] at hx
      exact mem_lowNbrs.2 ⟨hx.1, hX x hx.2⟩
    have hc : (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) ≤ l z := by
      simp only [l]; exact_mod_cast card_le_card hsub
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) #(lowNbrs G q z)) with h0 | hpos
    · have : (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) = 0 := by
        have := Nat.cast_nonneg (α := ℝ) #((G.neighborFinset z).filter fun x => x ∈ X)
        simp only [l] at hc; linarith
      rw [this, zero_div]; norm_num
    · rw [div_le_one hpos]; exact hc
  have htot : ∑ x ∈ X, income G q x ≤ Fintype.card V := by
    rw [hsum]
    calc ∑ z, (#((G.neighborFinset z).filter fun x => x ∈ X) : ℝ) / l z ≤ ∑ _z : V, (1 : ℝ) :=
          sum_le_sum fun z _ => hle z
      _ = Fintype.card V := by simp
  have hlow : (#X : ℝ) * (1 / ρ) ≤ ∑ x ∈ X, income G q x := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hinc
  have h2 : (#X : ℝ) * (1 / ρ) ≤ Fintype.card V := hlow.trans htot
  have h3 : (#X : ℝ) = ρ * ((#X : ℝ) * (1 / ρ)) := by field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 hρ.le

/-- **Case A** of every middle class: if every neighbour `z` of `x` has `l(z) ≤ ρ d(x)`
(and `x` is low, `d(x) > 0`), then `x` receives at least `1/ρ`. -/
theorem income_caseA {q ρ : ℝ} (hρ : 0 < ρ) {x : V} (hx : (G.degree x : ℝ) < q)
    (hd : 0 < G.degree x)
    (hl : ∀ z ∈ G.neighborFinset x, (#(lowNbrs G q z) : ℝ) ≤ ρ * G.degree x) :
    1 / ρ ≤ income G q x := by
  have hdR : (0 : ℝ) < G.degree x := by exact_mod_cast hd
  have hterm : ∀ z ∈ G.neighborFinset x, 1 / (ρ * G.degree x) ≤ 1 / (#(lowNbrs G q z) : ℝ) := by
    intro z hz
    have hmem : x ∈ lowNbrs G q z := mem_lowNbrs.2 ⟨((mem_neighborFinset _ _ _).1 hz).symm, hx⟩
    have hpos : (0 : ℝ) < #(lowNbrs G q z) := by exact_mod_cast card_pos.2 ⟨x, hmem⟩
    exact one_div_le_one_div_of_le hpos (hl z hz)
  calc 1 / ρ = ∑ _z ∈ G.neighborFinset x, 1 / (ρ * G.degree x) := by
        rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]; field_simp
    _ ≤ income G q x := sum_le_sum hterm

/-- Cauchy (AM-HM) for the reciprocal payments: `Σ_S 1/l ≥ |S|² / Σ_S l` for positive `l`. -/
theorem sum_inv_ge {ι : Type*} (S : Finset ι) (l : ι → ℝ) (hl : ∀ i ∈ S, 0 < l i) :
    (#S : ℝ) ^ 2 / ∑ i ∈ S, l i ≤ ∑ i ∈ S, 1 / l i := by
  have hT := Finset.sq_sum_div_le_sum_sq_div S (fun _ => (1 : ℝ)) hl
  simpa only [sum_const, nsmul_eq_mul, mul_one, one_pow] using hT

theorem sum_card_filter_comm {α β : Type*} (S : Finset α) (U : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ t ∈ S, #(U.filter (P t)) = ∑ θ ∈ U, #(S.filter fun t => P t θ) := by
  simp only [card_filter]; exact Finset.sum_comm

/-! ### The lower middle -/

/-- **Lower middle, general form.** With the cutoff `(1-e)Δ` (`0 < e < 2/3`, `eΔ ≥ 2`) and
`h = 1 + ⌈2/e⌉`: every `x` with `d(x) ≤ eΔ/2` and `ρ³ d(x) ≥ 3ρ + h` receives at least `1/ρ`. -/
theorem lm_income_gen (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {ρ e : ℝ} (hρ : 0 < ρ) (he : 0 < e) (he23 : e < 2 / 3) (hc2 : 2 ≤ e * G.maxDegree) {x : V}
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hd : 3 * ρ + ((1 + ⌈2 / e⌉₊ : ℕ) : ℝ) ≤ ρ ^ 3 * G.degree x) :
    1 / ρ ≤ income G ((1 - e) * G.maxDegree) x := by
  set q : ℝ := (1 - e) * G.maxDegree with hq
  set h : ℕ := 1 + ⌈2 / e⌉₊ with hh
  have hΔ0 : (0 : ℝ) < G.maxDegree := by
    by_contra h0; push Not at h0; nlinarith
  have hx : (G.degree x : ℝ) < q := by
    rw [hq]
    have : e * G.maxDegree / 2 < (1 - e) * G.maxDegree := by nlinarith
    linarith
  have hdx' : (G.degree x : ℝ) ≤ e * G.maxDegree + 2 := by nlinarith
  have hd0R : (0 : ℝ) < G.degree x := by
    by_contra h0; push Not at h0
    have : ρ ^ 3 * (G.degree x : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    have : (0 : ℝ) ≤ ((1 + ⌈2 / e⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd0 : 0 < G.degree x := by exact_mod_cast hd0R
  by_cases hA : ∀ z ∈ G.neighborFinset x, (#(lowNbrs G q z) : ℝ) ≤ ρ * G.degree x
  · exact income_caseA hρ hx hd0 hA
  push Not at hA
  obtain ⟨y, hy, hly⟩ := hA
  have hxy : G.Adj x y := (mem_neighborFinset _ _ _).1 hy
  obtain ⟨c, hcm⟩ := exists_colMinus_of_colorable hxy (hcrit x y hxy)
  set S := Sel c q x y
  set d := G.degree x
  have hScard : #S = cost G q y := card_Sel_eq hG hq hcm hx hdx'
  have hcosty : (#(lowNbrs G q y) : ℝ) ≤ cost G q y := by
    unfold cost; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (G.maxDegree - G.degree y)]
  have hsR : ρ * (d : ℝ) ≤ #S := by rw [hScard]; linarith
  have hSadj : ∀ z ∈ S, G.Adj x z := fun z hz => (mem_Sel.1 hz).2.1
  have hlpos : ∀ z ∈ S, (0 : ℝ) < #(lowNbrs G q z) := fun z hz => by
    exact_mod_cast card_pos.2 ⟨x, mem_lowNbrs.2 ⟨(hSadj z hz).symm, hx⟩⟩
  have hsum := sum_cost_Sel_le hG he hq hc2 hcm hx hdx
  have hd1 : 1 ≤ d := hd0
  have hsumR : (∑ z ∈ S, (#(lowNbrs G q z) : ℝ)) ≤ 3 * #S + (h : ℝ) * (d : ℝ) := by
    have h1 : (∑ z ∈ S, (#(lowNbrs G q z) : ℝ)) ≤ ∑ z ∈ S, (cost G q z : ℝ) :=
      sum_le_sum fun z _ => by unfold cost; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (G.maxDegree - G.degree z)]
    have h2 : ((∑ z ∈ S, cost G q z : ℕ) : ℝ) ≤ ((3 * #S + h * (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum
    push_cast [Nat.cast_sub hd1] at h2
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith
  have harith := lm9_arith (e := ρ) (s := #S) (d := d) (h := h) hρ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hsR (by linarith)
  have hSpos : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) hsR
  have hden : (0 : ℝ) < ∑ z ∈ S, (#(lowNbrs G q z) : ℝ) := by
    obtain ⟨z0, hz0⟩ : S.Nonempty := card_pos.1 (by exact_mod_cast hSpos)
    exact sum_pos hlpos ⟨z0, hz0⟩
  have hC := sum_inv_ge S (fun z => (#(lowNbrs G q z) : ℝ)) hlpos
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  calc 1 / ρ ≤ (#S : ℝ) ^ 2 / (3 * #S + (h : ℝ) * (d : ℝ)) := by
        rw [div_le_div_iff₀ hρ (by positivity)]; linarith
    _ ≤ (#S : ℝ) ^ 2 / ∑ z ∈ S, (#(lowNbrs G q z) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hden hsumR
    _ ≤ ∑ z ∈ S, 1 / (#(lowNbrs G q z) : ℝ) := hC
    _ ≤ income G q x := income_ge_sum q S hSadj

/-- `⌈2 / (13/20)⌉ = 4`. -/
theorem ceil_two_div_13_20 : ⌈(2 : ℝ) / (13 / 20)⌉₊ = 4 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

end Caochen.Q4
