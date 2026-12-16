import OverfullExplicit.Partition.PartEProc

/-!
# The direct partition: the statement and its constants

* `PartitionThmE`: the four-branch partition lemma as a Prop (proved: `partitionThmE`);
* `PartitionThmEDense`: the dense three-branch form (proved: `partitionThmEDense`);
* `econ_overfull` (`k = 2^24`): `θ = 1/(8k)`, `x₀ = 13/(5k)`, `ρ = 1/10`, `τ₁ = 3/125000`,
  `τ₂ = 1/400`, automatic cuts `τP = τ₃ = 9/50`, pruned `u₂ = 121/10⁶`, `uP = 241/10⁶`,
  `u₃ = 2947/10⁵`;
* `econ_dense` (`k = 2^18`): `τ₁ = 1/400`, `u₂ = 135/10⁴`, `uP = 293/10⁴` (the three-cell fields
  are not used by the dense form), automatic `τA = 9/50` with `w = 401/100 - 2δ₂` (`n ≤ 2Δ + 2`,
  `Δ ≥ 400`);
* `lowSet_card_le`: the exceptional count of `DefThmK` (`≤ 13n/(15k)`) is `≤ x₀Δ` with
  `x₀ = 13/(5k)` (as `n < 3Δ`).
-/

namespace OverfullExplicit.Partition
namespace EPart

open Finset

/-- **the direct partition lemma** (text): for the constants `θ ρ x₀ τ₁ τ₂ τP τ₃ u₂ uP u₃`, a graph
with `n < 3Δ` and at most `x₀Δ` vertices of degree below `(1 - θ)Δ` has a partition in one of four
branches (one cell / two invariant cells / exchanged pair / three cells). -/
def PartitionThmE (θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    0 < H.maxDegree → (Fintype.card V : ℝ) < 3 * H.maxDegree →
    ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree →
    (∃ part bip side, OutE H part bip side H.maxDegree θ 0 ρ x0 τ1 0 0) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ2 (τ1 / 2) u2) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τP τ1 uP) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τ3 (τ1 / 2 + τ2) u3)

/-- **the direct partition lemma, dense form** (text): with `2n ≤ (w + 2δ₂)Δ`, three branches, the
two-cell branch with the automatic cut `τA`. -/
def PartitionThmEDense (θ ρ x0 τ1 τA τP u2 uP w : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
    0 < H.maxDegree → (Fintype.card V : ℝ) < 3 * H.maxDegree →
    ((lowSet H θ H.maxDegree).card : ℝ) ≤ x0 * H.maxDegree →
    2 * (Fintype.card V : ℝ) ≤ (w + 2 * (1 - θ - ρ - x0 - u2)) * H.maxDegree →
    (∃ part bip side, OutE H part bip side H.maxDegree θ 0 ρ x0 τ1 0 0) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τA (τ1 / 2) u2 ∧ 2 ≤ wcount part bip) ∨
    (∃ part bip side, OutE H part bip side H.maxDegree θ ρ ρ x0 τP τ1 uP ∧ 2 ≤ wcount part bip)

theorem partitionThmEDense {θ ρ x0 τ1 τ2 τP τ3 u2 uP u3 τA w : ℝ}
    (hc : ECon θ ρ x0 τ1 τ2 τP τ3 u2 uP u3) (hw : 0 ≤ w)
    (hA1 : τA ≤ 1 / 4 * (1 - θ - ρ - x0 - u2) - (1 / 4) ^ 2 / 2)
    (hA2 : τA ≤ w / 2 * (1 - θ - ρ - x0 - u2) - (w / 2) ^ 2 / 2) :
    PartitionThmEDense θ ρ x0 τ1 τA τP u2 uP w :=
  fun _ _ _ _ _ hΔ0 hn hU0 hdn => partitionE_dense hc hΔ0 hn hU0 hdn hw hA1 hA2

/-! ### The overfull constants (`k = 2^24`) -/

/-- `θ = 1/(8k)` -/
noncomputable def θk (k : ℕ) : ℝ := 1 / (8 * (k : ℝ))
/-- `x₀ = 13/(5k)` -/
noncomputable def x0k (k : ℕ) : ℝ := 13 / (5 * (k : ℝ))

/-- **The exceptional count**: `|{d < (1 - 1/(8k))Δ}| ≤ 13n/(15k)` and `n < 3Δ` give `≤ x₀Δ`,
`x₀ = 13/(5k)` (the form of `DefThmK`). -/
theorem lowSet_card_le {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {k : ℕ} (hk : 0 < k) (hn : (Fintype.card V : ℝ) < 3 * H.maxDegree)
    (hX : (((Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * H.maxDegree).card : ℕ) : ℝ) ≤
      13 / (15 * (k : ℝ)) * Fintype.card V) :
    ((lowSet H (θk k) H.maxDegree).card : ℝ) ≤ x0k k * H.maxDegree := by
  have e : lowSet H (θk k) H.maxDegree =
      Finset.univ.filter fun v => (H.degree v : ℝ) < (1 - 1 / (8 * (k : ℝ))) * H.maxDegree := rfl
  rw [e]
  refine hX.trans ?_
  unfold x0k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : 13 / (15 * (k : ℝ)) * Fintype.card V ≤ 13 / (15 * (k : ℝ)) * (3 * H.maxDegree) :=
    mul_le_mul_of_nonneg_left hn.le (by positivity)
  have e2 : 13 / (15 * (k : ℝ)) * (3 * H.maxDegree) = 13 / (5 * (k : ℝ)) * H.maxDegree := by
    field_simp; ring
  linarith

end EPart
end OverfullExplicit.Partition
