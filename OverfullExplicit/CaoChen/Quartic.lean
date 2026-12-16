/-
Fourth-power Cao-Chen, part 4: the assembly, with the
threshold `Δ ≥ 2^16 k^4`.

Part of the Cao-Chen formalisation of this project (bespoke code, Apache-2.0 compatible).
-/
import OverfullExplicit.CaoChen.QUpper
import OverfullExplicit.CaoChen.QLow

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# The fourth-power Cao-Chen theorem

`ρ = 1/(4k)`, so `1/ρ = 4k`. Three classes, each of size at most `ρ n`:
* LOW `= {d < D₀}`, `D₀ = 320k³ + 48k²` (`low_count` with `D = D₀ - 1`;
  `(96k + 1)(D₀ - 1) ≤ Δ`);
* LM `= {D₀ ≤ d ≤ Δ/4}` (reciprocal payments with cutoff `Δ/2`, `lm_income`;
  `ρ³ D₀ = 5 + 3ρ` exactly);
* UM `= {Δ/4 < d < (1-ρ)Δ}` (reciprocal payments with cutoff `(1-ρ)Δ`, `um_income` with
  `n = 4k - 1`, `L₁ = ⌊Δ/(128k²)⌋`, `N₁ = 4k L₁`; `um_real`).
Every other vertex has degree `≥ (1-ρ)Δ`, so `Σ d ≥ (1-3ρ)(1-ρ) n Δ ≥ (1 - 1/k) n Δ`.
-/

namespace Caochen.Q4

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen

theorem sub_cast_le (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith

/-- The real arithmetic of the upper middle at `Δ ≥ 10240 K⁴` (`ρ = 1/(3K)`, `e = 1/(8K)`,
`b = 13/40`, `L₁ = ⌊Δ/(56K²)⌋`). -/
theorem um_real {K D Zc A L' A' M' : ℝ} (hK : 2 ≤ K) (hD : 10240 * K ^ 4 ≤ D)
    (hZ : 23 * D + 1680 * K - 6720 * K ^ 2 ≤ 420 * K * Zc) (hA : D + 8 * K < 8 * K * A)
    (hL : D - 1344 * K ^ 3 + 168 * K ^ 2 ≤ 56 * K ^ 2 * L') (hA' : A - 24 * K + 2 ≤ A')
    (hM : D - 192 * K ^ 2 + 16 * K ≤ 8 * K * M') :
    A * D * (Zc + D) < Zc * (L' * (A' * M')) := by
  have hK0 : 0 < K := by linarith
  have hK2 : 4 ≤ K ^ 2 := by linarith [mul_le_mul hK hK (by norm_num) (by linarith)]
  have hK3 : 8 ≤ K ^ 3 := by linarith [mul_le_mul_of_nonneg_left hK (by positivity : (0:ℝ) ≤ K ^ 2)]
  have hK4 : K ^ 3 * 2 ≤ K ^ 4 := by
    have : K ^ 4 = K ^ 3 * K := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hK (by positivity)
  have hK32 : K ^ 2 * 2 ≤ K ^ 3 := by
    have : K ^ 3 = K ^ 2 * K := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hK (by positivity)
  have hD0 : 0 < D := by linarith
  -- simplified lower bounds
  have hL2 : 93 * D ≤ 5600 * K ^ 2 * L' := by linarith
  have hZ2 : 114 * D ≤ 2100 * K * Zc := by linarith
  have hM2 : 99 * D ≤ 800 * K * M' := by linarith
  have hA0 : 1280 * K ^ 3 < A := by
    have h1 : 8 * K * (1280 * K ^ 3) ≤ D := by linarith
    exact lt_of_mul_lt_mul_left (by linarith) (by linarith : (0:ℝ) ≤ 8 * K)
  have hA2 : 99 * A ≤ 100 * A' := by linarith [mul_le_mul_of_nonneg_left hK2 hK0.le]
  have hZ0 : 0 < Zc := pos_of_mul_pos_right (by linarith : 0 < K * Zc) hK0.le
  have hL0 : 0 < L' := pos_of_mul_pos_right (by linarith : 0 < K ^ 2 * L') (by positivity)
  have hM0 : 0 < M' := pos_of_mul_pos_right (by linarith : 0 < K * M') hK0.le
  have hA'0 : 0 < A' := by linarith
  have hApos : 0 < A := by linarith
  -- `448000000 K³ (Zc + D) < 911493 Zc D`
  have key1 : 448000000 * K ^ 3 * (Zc + D) < 911493 * Zc * D := by
    have h1 : 0 ≤ 911493 * D - 448000000 * K ^ 3 := by linarith
    have h2 : 114 * D * (911493 * D - 448000000 * K ^ 3) ≤
        2100 * K * Zc * (911493 * D - 448000000 * K ^ 3) :=
      mul_le_mul_of_nonneg_right hZ2 h1
    have h3 : 2100 * K * (448000000 * K ^ 3 * D) < 114 * D * (911493 * D - 448000000 * K ^ 3) := by
      have h4 : 2100 * K * (448000000 * K ^ 3) < 114 * (911493 * D - 448000000 * K ^ 3) := by
        linarith
      have := mul_lt_mul_of_pos_right h4 hD0
      linarith
    have h5 : 2100 * K * (448000000 * K ^ 3 * (Zc + D)) < 2100 * K * (911493 * Zc * D) := by
      linarith
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  -- the product of the lower bounds
  have hprod : 911493 * (Zc * A * D ^ 2) ≤ Zc * (L' * (A' * M')) * (448000000 * K ^ 3) := by
    have e1 : Zc * (L' * (A' * M')) * (448000000 * K ^ 3) =
        Zc * ((5600 * K ^ 2 * L') * ((100 * A') * (800 * K * M'))) := by ring
    rw [e1]
    have h1 : (93 * D) * ((99 * A) * (99 * D)) ≤
        (5600 * K ^ 2 * L') * ((100 * A') * (800 * K * M')) := by
      apply mul_le_mul hL2 (mul_le_mul hA2 hM2 (by positivity) (by positivity)) (by positivity)
        (by positivity)
    have := mul_le_mul_of_nonneg_left h1 hZ0.le
    linarith
  have hfin : A * D * (Zc + D) * (448000000 * K ^ 3) <
      Zc * (L' * (A' * M')) * (448000000 * K ^ 3) := by
    have : A * D * (Zc + D) * (448000000 * K ^ 3) = A * D * (448000000 * K ^ 3 * (Zc + D)) := by
      ring
    rw [this]
    have h2 : A * D * (448000000 * K ^ 3 * (Zc + D)) < A * D * (911493 * Zc * D) :=
      mul_lt_mul_of_pos_left key1 (by positivity)
    linarith
  exact lt_of_mul_lt_mul_right hfin (by positivity)

/-- The upper-middle arithmetic hypothesis of `um_income_gen` at `Δ ≥ 10240 k⁴`, with
`ρ = 1/(3k)`, `e = 1/(8k)`, `b = 13/40`, `n = 8k - 1`, `L₁ = ⌊Δ/(56k²)⌋`, `N₁ = 3k L₁`. -/
theorem um_harith {k Δ : ℕ} (hk : 2 ≤ k) (hΔ : 10240 * k ^ 4 ≤ Δ) :
    ∀ Zc A : ℕ, 1 / (3 * (k : ℝ)) * (13 / 40 * Δ) + 4 - 2 * (((8 * k - 1 : ℕ) : ℝ) + 1) -
        ((3 * k * (Δ / (56 * k ^ 2)) : ℕ) : ℝ) < Zc →
      1 / (8 * (k : ℝ)) * Δ + 1 < A →
      A * Δ * (Zc + Δ) < Zc * ((Δ / (56 * k ^ 2) - 2 - 3 * (8 * k - 1 - 1)) *
        ((A - (3 * (8 * k - 1 - 1) + 4)) *
          (⌊1 / (8 * (k : ℝ)) * Δ⌋₊ + 1 - (3 * (8 * k - 1 - 1) + 4)))) := by
  intro Zc A hZc hA
  set K : ℝ := (k : ℝ) with hKdef
  set D : ℝ := (Δ : ℝ) with hDdef
  have hK : (2 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast hk
  have hK0 : 0 < K := by linarith
  have hDK : 10240 * K ^ 4 ≤ D := by
    have : ((10240 * k ^ 4 : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hΔ
    push_cast at this; linarith
  set L₁ := Δ / (56 * k ^ 2) with hL₁
  have hpos : 0 < 56 * k ^ 2 := by positivity
  have hL1a : 56 * K ^ 2 * (L₁ : ℝ) ≤ D := by
    have := Nat.mul_div_le Δ (56 * k ^ 2)
    have : ((56 * k ^ 2 * L₁ : ℕ) : ℝ) ≤ Δ := by exact_mod_cast this
    push_cast at this; linarith
  have hL1b : D < 56 * K ^ 2 * ((L₁ : ℝ) + 1) := by
    have := Nat.lt_mul_div_succ Δ hpos
    have : (Δ : ℝ) < ((56 * k ^ 2 * (L₁ + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have e1 : ((8 * k - 1 : ℕ) : ℝ) + 1 = 8 * K := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((3 * (8 * k - 1 - 1) + 4 : ℕ) : ℝ) = 24 * K - 2 := by
    rw [show 3 * (8 * k - 1 - 1) + 4 = 24 * k - 2 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have e3 : ((2 + 3 * (8 * k - 1 - 1) : ℕ) : ℝ) = 24 * K - 4 := by
    rw [show 2 + 3 * (8 * k - 1 - 1) = 24 * k - 4 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1] at hZc
  push_cast at hZc
  have hZ : 23 * D + 1680 * K - 6720 * K ^ 2 ≤ 420 * K * Zc := by
    have h1 : 1 / (3 * K) * (13 / 40 * D) = 13 * D / (120 * K) := by field_simp; ring
    rw [h1] at hZc
    have h2 : 420 * K * (13 * D / (120 * K)) = 91 / 2 * D := by field_simp; ring
    have h3 : 420 * K * (13 * D / (120 * K) + 4 - 2 * (8 * K) - 3 * K * L₁) < 420 * K * Zc :=
      mul_lt_mul_of_pos_left hZc (by positivity)
    linarith
  have hA' : D + 8 * K < 8 * K * A := by
    have h1 : 1 / (8 * K) * D = D / (8 * K) := by ring
    rw [h1] at hA
    have h3 : 8 * K * (D / (8 * K) + 1) < 8 * K * A := mul_lt_mul_of_pos_left hA (by positivity)
    have h2 : 8 * K * (D / (8 * K)) = D := by field_simp
    linarith
  have hL : D - 1344 * K ^ 3 + 168 * K ^ 2 ≤
      56 * K ^ 2 * ((L₁ - 2 - 3 * (8 * k - 1 - 1) : ℕ) : ℝ) := by
    have h1 := sub_cast_le L₁ (2 + 3 * (8 * k - 1 - 1))
    rw [Nat.sub_sub, e3] at *
    have h2 : 56 * K ^ 2 * ((L₁ : ℝ) - (24 * K - 4)) ≤
        56 * K ^ 2 * ((L₁ - (2 + 3 * (8 * k - 1 - 1)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hAA : (A : ℝ) - 24 * K + 2 ≤ ((A - (3 * (8 * k - 1 - 1) + 4) : ℕ) : ℝ) := by
    have := sub_cast_le A (3 * (8 * k - 1 - 1) + 4)
    rw [e2] at this; linarith
  have hM : D - 192 * K ^ 2 + 16 * K ≤
      8 * K * ((⌊1 / (8 * K) * D⌋₊ + 1 - (3 * (8 * k - 1 - 1) + 4) : ℕ) : ℝ) := by
    have h1 : ((⌊1 / (8 * K) * D⌋₊ : ℝ) + 1) - (24 * K - 2) ≤
        ((⌊1 / (8 * K) * D⌋₊ + 1 - (3 * (8 * k - 1 - 1) + 4) : ℕ) : ℝ) := by
      have := sub_cast_le (⌊1 / (8 * K) * D⌋₊ + 1) (3 * (8 * k - 1 - 1) + 4)
      rw [e2] at this
      exact_mod_cast this
    have h2 := Nat.lt_floor_add_one (1 / (8 * K) * D)
    have h3 : 8 * K * (1 / (8 * K) * D) = D := by field_simp
    have h4 : 8 * K * (1 / (8 * K) * D - (24 * K - 2)) ≤
        8 * K * ((⌊1 / (8 * K) * D⌋₊ + 1 - (3 * (8 * k - 1 - 1) + 4) : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  have := um_real hK hDK hZ hA' hL hAA hM
  rw [hKdef, hDdef] at this
  rw [hKdef, hDdef]
  exact_mod_cast this

end Caochen.Q4

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen.Q4

/-- **Cao-Chen with error `1/k`, threshold `Δ ≥ 10240 k^4`, and the exceptional count** (as used by
the deficiency interface `DefE`): besides the degree sum, at most `13n/(15k)` vertices have degree below
`(1 - 1/(8k))Δ` (the set `LOW ∪ LM ∪ UM` of the proof, `hXc`). -/
def CaoChenQuarticExcThm : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10240 * k ^ 4 ≤ G.maxDegree → (∀ v, 0 < G.degree v) →
    IsEmpty (G.lineGraph.Coloring (Fin G.maxDegree)) →
    (∀ e ∈ G.edgeSet, Nonempty ((G.deleteEdges {e}).lineGraph.Coloring (Fin G.maxDegree))) →
    (k - 1) * Fintype.card V * G.maxDegree ≤ k * ∑ v, G.degree v ∧
    (((Finset.univ.filter fun v => (G.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * G.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card V

/-- **Cao-Chen with error `1/k` and threshold `Δ ≥ 10240 k^4`** (fourth power,
with the error split `1/k ≥ 1/(5k) + 1/(3k) + 1/(3k) + 1/(8k)` over LOW, LM, UM and the final
cutoff), with the exceptional count `hXc` exported. -/
theorem caochen_H2_quartic_exc : CaoChenQuarticExcThm := by
  intro k hk V _ G _ hΔ hpos hcol hcrit
  classical
  have hG : IsClassTwo G := fun ⟨C⟩ => hcol.elim C
  have hcrit' : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree :=
    fun u v h => hcrit _ h
  set Δ := G.maxDegree with hΔdef
  set n := Fintype.card V with hn
  have hdeg : ∀ v, 2 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (hpos v)
    exact two_le_degree' hG hcrit' hw.symm
  have hk3 : k ^ 2 * 2 ≤ k ^ 3 := by
    rw [show k ^ 3 = k ^ 2 * k by ring]; exact Nat.mul_le_mul_left _ hk
  have hk4 : k ^ 3 * 2 ≤ k ^ 4 := by
    rw [show k ^ 4 = k ^ 3 * k by ring]; exact Nat.mul_le_mul_left _ hk
  have hk2 : 4 ≤ k ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hk 2)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0R : (0 : ℝ) < k := by linarith
  set D₀ := 135 * k ^ 3 + 27 * k ^ 2 with hD₀
  have hD₀1 : 1 ≤ D₀ := by omega
  -- LOW: `|LOW| ≤ n/(5k)`
  set LOW := (univ : Finset V).filter fun v => G.degree v < D₀
  have hLOW : 5 * k * #LOW ≤ n := by
    have hpoly : (60 * k + 1) * D₀ ≤ Δ := by
      have : (60 * k + 1) * D₀ ≤ 10240 * k ^ 4 := by rw [hD₀]; linarith
      omega
    have h7 : 7 * (D₀ - 1) + 9 ≤ Δ := by
      have : 121 * D₀ ≤ (60 * k + 1) * D₀ := Nat.mul_le_mul_right _ (by omega)
      omega
    have hc := low_count12 hG hcrit' hdeg (D₀ - 1) (by omega) h7
    have hset : (univ : Finset V).filter (fun t => G.degree t ≤ D₀ - 1) = LOW := by
      ext v; simp only [LOW, mem_filter, mem_univ, true_and]; omega
    rw [hset] at hc
    set X := Δ + 1 - (D₀ - 1)
    have hX : 60 * k * (D₀ - 1) ≤ X := by
      have : 60 * k * (D₀ - 1) + (D₀ - 1) ≤ Δ := by
        have : (60 * k + 1) * (D₀ - 1) ≤ (60 * k + 1) * D₀ := Nat.mul_le_mul_left _ (by omega)
        linarith
      omega
    have hX0 : 0 < X := by omega
    have : 5 * k * #LOW * X ≤ n * X := by
      calc 5 * k * #LOW * X = 5 * k * (#LOW * X) := by ring
        _ ≤ 5 * k * (12 * (D₀ - 1) * n) := Nat.mul_le_mul_left _ hc
        _ = (60 * k * (D₀ - 1)) * n := by ring
        _ ≤ X * n := Nat.mul_le_mul_right _ hX
        _ = n * X := by ring
    exact Nat.le_of_mul_le_mul_right this hX0
  have hLOWR : (#LOW : ℝ) ≤ 1 / (5 * k) * n := by
    have : ((5 * k * #LOW : ℕ) : ℝ) ≤ n := by exact_mod_cast hLOW
    push_cast at this
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  have hΔR : ((10240 * k ^ 4 : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hΔ
  push_cast at hΔR
  have hk4R : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have : 16 ≤ k ^ 4 := by linarith
    exact_mod_cast this
  -- LM: `|LM| ≤ n/(3k)` (cutoff `7Δ/20`, `e = 13/20`, `h = 5`)
  set LM := (univ : Finset V).filter fun v => D₀ ≤ G.degree v ∧ 40 * G.degree v ≤ 13 * Δ
  have hLM : (#LM : ℝ) ≤ 1 / (3 * k) * n := by
    refine card_le_of_income (G := G) (q := (1 - 13 / 20) * Δ) (by positivity) LM
      (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      have : (40 * G.degree x : ℝ) ≤ 13 * Δ := by exact_mod_cast h2
      have : (2 : ℝ) ≤ G.degree x := by exact_mod_cast hdeg x
      linarith
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
      have h2' : (40 * G.degree x : ℝ) ≤ 13 * Δ := by exact_mod_cast h2
      refine lm_income_gen hG hcrit' (ρ := 1 / (3 * k)) (e := 13 / 20) (by positivity) (by norm_num) (by norm_num)
        (by linarith) (by linarith) ?_
      rw [ceil_two_div_13_20]
      have h1' : ((135 * k ^ 3 + 27 * k ^ 2 : ℕ) : ℝ) ≤ G.degree x := by exact_mod_cast h1
      push_cast at h1' ⊢
      have e : (1 / (3 * (k : ℝ))) ^ 3 * (135 * (k : ℝ) ^ 3 + 27 * (k : ℝ) ^ 2) =
          3 * (1 / (3 * k)) + 5 := by field_simp; ring
      rw [← e]
      exact mul_le_mul_of_nonneg_left h1' (by positivity)
  -- UM: `|UM| ≤ n/(3k)` (cutoff `(1 - 1/(8k))Δ`)
  set UM := (univ : Finset V).filter fun v =>
    13 * Δ < 40 * G.degree v ∧ (G.degree v : ℝ) < (1 - 1 / (8 * k)) * Δ
  have hUM : (#UM : ℝ) ≤ 1 / (3 * k) * n := by
    refine card_le_of_income (by positivity) UM (fun x hx => (mem_filter.1 hx).2.2) (fun x hx => ?_)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    have h1' : (13 * Δ : ℝ) < 40 * G.degree x := by exact_mod_cast h1
    have hceil : ⌈1 / (1 / (8 * (k : ℝ)))⌉₊ ≤ (8 * k - 1) + 1 := by
      have : 1 / (1 / (8 * (k : ℝ))) = ((8 * k : ℕ) : ℝ) := by push_cast; field_simp
      rw [this, Nat.ceil_natCast]; omega
    have hn1 : 1 ≤ (((8 * k - 1 : ℕ) : ℝ) + 1) * (1 / (8 * k)) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      rw [show (8 * (k : ℝ) - 1 + 1) = 8 * k by ring]; field_simp; rfl
    have hL1 : 0 < Δ / (56 * k ^ 2) := by
      apply Nat.div_pos _ (by positivity)
      have : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      linarith
    have hLN : ((Δ / (56 * k ^ 2) : ℕ) : ℝ) ≤
        1 / (3 * k) * ((3 * k * (Δ / (56 * k ^ 2)) : ℕ) : ℝ) := by
      push_cast
      rw [← mul_assoc, show 1 / (3 * (k : ℝ)) * (3 * k) = 1 by field_simp, one_mul]
    exact um_income_gen hG hcrit' (ρ := 1 / (3 * k)) (e := 1 / (8 * k)) (b := 13 / 40)
      (by positivity) (by positivity) (by norm_num) (8 * k - 1) hn1 hceil
      (Δ / (56 * k ^ 2)) (3 * k * (Δ / (56 * k ^ 2))) hL1 hLN (um_harith hk hΔ)
      (by linarith) h2
  -- the rest has degree at least `(1 - 1/(8k)) Δ`
  set X := LOW ∪ LM ∪ UM
  have hrest : ∀ v ∉ X, (1 - 1 / (8 * (k : ℝ))) * Δ ≤ G.degree v := by
    intro v hv
    simp only [X, LOW, LM, UM, mem_union, mem_filter, mem_univ, true_and, not_or, not_and,
      not_lt] at hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    have h4 : 13 * Δ < 40 * G.degree v := by
      by_contra h; push Not at h; exact absurd (h2 h1) (by omega)
    exact h3 h4
  have hXc : (#X : ℝ) ≤ 13 / (15 * k) * n := by
    have h1 : #X ≤ #LOW + #LM + #UM := by
      have := card_union_le (LOW ∪ LM) UM
      have := card_union_le LOW LM
      have hXeq : #X = #(LOW ∪ LM ∪ UM) := rfl
      omega
    have : (#X : ℝ) ≤ #LOW + #LM + #UM := by exact_mod_cast h1
    have e : 13 / (15 * (k : ℝ)) * n = 1 / (5 * k) * n + 1 / (3 * k) * n + 1 / (3 * k) * n := by
      field_simp; ring
    linarith
  set ρD : ℝ := 1 / (8 * (k : ℝ)) with hρD
  have hsum : ((n : ℝ) - #X) * ((1 - ρD) * Δ) ≤ ∑ v, (G.degree v : ℝ) := by
    have h1 : ∑ v ∈ univ \ X, (1 - ρD) * (Δ : ℝ) ≤ ∑ v ∈ univ \ X, (G.degree v : ℝ) :=
      sum_le_sum fun v hv => hrest v (mem_sdiff.1 hv).2
    have h2 : ∑ v ∈ univ \ X, (G.degree v : ℝ) ≤ ∑ v, (G.degree v : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    rw [sum_const, card_sdiff_of_subset (subset_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub (card_le_univ X)] at h1
    linarith
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hρD1 : ρD ≤ 1 := by
    rw [hρD, div_le_iff₀ (by positivity)]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hmain : (1 - 1 / (k : ℝ)) * n * Δ ≤ ∑ v, (G.degree v : ℝ) := by
    have h1 : ((n : ℝ) - 13 / (15 * k) * n) * ((1 - ρD) * Δ) ≤ ((n : ℝ) - #X) * ((1 - ρD) * Δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hΔ0)
    have h2 : (1 - 1 / (k : ℝ)) * n * Δ ≤ ((n : ℝ) - 13 / (15 * k) * n) * ((1 - ρD) * Δ) := by
      have e : ((n : ℝ) - 13 / (15 * k) * n) * ((1 - ρD) * Δ) - (1 - 1 / (k : ℝ)) * n * Δ =
          (1 / (120 * k) + 13 / (120 * k ^ 2)) * n * Δ := by
        rw [hρD]; field_simp; ring
      have : 0 ≤ (1 / (120 * (k : ℝ)) + 13 / (120 * k ^ 2)) * n * Δ := by positivity
      linarith
    linarith
  have hreal : ((k : ℝ) - 1) * n * Δ ≤ k * ∑ v, (G.degree v : ℝ) := by
    have e : ((k : ℝ) - 1) * n * Δ = k * ((1 - 1 / (k : ℝ)) * n * Δ) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hmain (by positivity)
  have hcast : (((k - 1) * n * Δ : ℕ) : ℝ) ≤ ((k * ∑ v, G.degree v : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    exact hreal
  refine ⟨by exact_mod_cast hcast, ?_⟩
  have hsub : (univ.filter fun v => (G.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * Δ) ⊆ X := by
    intro v hv
    by_contra hvX
    have h1 := hrest v hvX
    have h2 := (mem_filter.1 hv).2
    linarith
  calc ((#(univ.filter fun v => (G.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * Δ) : ℕ) : ℝ)
      ≤ (#X : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ 13 / (15 * k) * n := hXc

end Caochen
