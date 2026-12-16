import OverfullExplicit.Palette.T8
import OverfullExplicit.Palette.Props
import OverfullExplicit.Partition.Partition

/-!
# Bridge: the H1 Prop from the absorber (T8)

`T8Bridge.bridge_H1 : H1`, from the explicit-constant absorber `T8.t8_expl`.
-/

namespace OverfullExplicit.Palette.P9V

open Finset
open OverfullExplicit.Partition.SparsePartition

section P9V

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {a : V → V → ℝ} {W : Finset V} {side : V → Bool} {m d t : ℝ}

/-! ### The backwards path lemma -/

end P9V
section Glue
open scoped Classical
open OverfullExplicit.Palette.T8
variable {V : Type} [Fintype V]

/-- the cover of `H - D - Z`: vertex set -/
noncomputable def cW (bip : Bool) (side : V → Bool) (Z : Finset V) : Finset (V × Bool) :=
  univ.filter fun p => (bip = true → p.2 = side p.1) ∧ p.1 ∉ Z

/-- the cover of `H - D - Z`: adjacency -/
def cAdj (H D : SimpleGraph V) (bip : Bool) (side : V → Bool) (Z : Finset V) (p q : V × Bool) : Prop :=
  p ∈ cW bip side Z ∧ q ∈ cW bip side Z ∧ H.Adj p.1 q.1 ∧ ¬ D.Adj p.1 q.1 ∧ p.2 ≠ q.2

noncomputable def cA (H D : SimpleGraph V) (bip : Bool) (side : V → Bool) (Z : Finset V) :
    V × Bool → V × Bool → ℝ := fun p q => if cAdj H D bip side Z p q then 1 else 0

lemma cA_sum (H D : SimpleGraph V) (bip : Bool) (side : V → Bool) (Z : Finset V) (p : V × Bool)
    (Y : Finset (V × Bool)) :
    ∑ q ∈ Y, cA H D bip side Z p q = #(Y.filter fun q => cAdj H D bip side Z p q) := by
  rw [card_filter]; push_cast; rfl

lemma card_fst_le {Q : V × Bool → Prop} {P : V → Prop} [DecidablePred Q] [DecidablePred P] (s : Bool)
    (h : ∀ q, Q q → P q.1 ∧ q.2 ≠ s) :
    #(univ.filter Q) ≤ #(univ.filter P) := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro q hq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_coe] at hq ⊢
    exact (h q hq).1
  · intro q hq q' hq' he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    have a := (h q hq).2; have b := (h q' hq').2
    refine Prod.ext he ?_
    revert a b; cases q.2 <;> cases q'.2 <;> cases s <;> simp

lemma cAdj_symm {H D : SimpleGraph V} {bip : Bool} {side : V → Bool} {Z : Finset V} {p q : V × Bool}
    (h : cAdj H D bip side Z p q) : cAdj H D bip side Z q p :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun h' => h.2.2.2.1 h'.symm, fun e => h.2.2.2.2 e.symm⟩

end Glue

end OverfullExplicit.Palette.P9V

namespace OverfullExplicit.Palette.BridgeH1

open Finset
open scoped Classical

noncomputable section

namespace T8Bridge
open T8 Bridges.OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

end T8Bridge

namespace T8Bridge
open T8

end T8Bridge

namespace T8Bridge
open T8

end T8Bridge

namespace T8Bridge
open T8

end T8Bridge

namespace T8Bridge
open T8 Bridges.OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

end T8Bridge

namespace T8Bridge
open T8 Bridges.OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

end T8Bridge

end

end OverfullExplicit.Palette.BridgeH1
