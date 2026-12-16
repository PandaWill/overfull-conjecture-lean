import OverfullExplicit.Palette.Walks
import OverfullExplicit.Palette.Greedy

/-!
# T10 (reserve lemma) and S6 (concentration)

Contents:
* S6: Chernoff-type tails via exponential moments (`tail_upper`, `tail_lower`, constants 1/4).
* Coin model on `Sym2 W -> Bool`, block indicators, mgf of sums over disjoint blocks (`blocks_upper/lower`).
* `sample_exists`: sparse random subgraph with many completions (union bound).
* `greedy_exists`: greedy completion of each sampled edge to an allowed triangle with fresh edges
  and bounded third-vertex load.
* `reserve_abstract`: abstract T10 (any graph with an allowed-triangle system).
-/

namespace OverfullExplicit.Palette
set_option linter.all false

open MeasureTheory ProbabilityTheory Real Finset

namespace T10

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section gplus
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

variable {Δ : ℕ} (H : SimpleGraph V) (P : V → Finset (Fin Δ))

/-- adjacency of the augmented graph `G⁺` on `V ⊕ Fin Δ`. -/
def gadj : V ⊕ Fin Δ → V ⊕ Fin Δ → Prop
  | .inl u, .inl v => H.Adj u v
  | .inl v, .inr c => c ∈ P v
  | .inr c, .inl v => c ∈ P v
  | .inr _, .inr _ => False

/-- the augmented graph `G⁺` : `H` plus colour vertices joined to the vertices whose palette has them. -/
def Gp : SimpleGraph (V ⊕ Fin Δ) where
  Adj := gadj H P
  symm := ⟨by
    rintro (u | c) (v | d) h <;> simp_all [gadj, SimpleGraph.adj_comm]⟩
  loopless := ⟨by rintro (u | c) <;> simp [gadj]⟩

/-- allowed triangles of `G⁺` : triangles with a colour vertex. -/
def Alw (a b z : V ⊕ Fin Δ) : Prop :=
  (Gp H P).Adj a b ∧ (Gp H P).Adj a z ∧ (Gp H P).Adj b z ∧ (a.isRight ∨ b.isRight ∨ z.isRight)

end gplus

section main
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ}

/-! ### Degree forms: the walk hypothesis is only used for the degree bound -/

end main

end T10

end OverfullExplicit.Palette
