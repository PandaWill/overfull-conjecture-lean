import OverfullExplicit.Palette.Assembly
import OverfullExplicit.Palette.T10
import OverfullExplicit.Palette.T11
import OverfullExplicit.Palette.T11Cut
import OverfullExplicit.Palette.T11Asym
import OverfullExplicit.Palette.BridgeH1
import OverfullExplicit.Palette.T9Eq

/-!
# Bridges: H3 from T10, H4 from T11

`Bridges.bridge_H3 : H3` from `T10.t10_pow` and `Bridges.bridge_H4 : H4` from `T11.t11_core` /
`T11.t11_ordinary`.  (The T9 leaf `T9.t9_site_const` has exactly the text of `H2`.)
-/

namespace OverfullExplicit.Palette.Bridges

set_option linter.all false

open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

namespace Bridges
end Bridges

open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

namespace Bridges
section B3b
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

lemma card_filter_sum (q : V ⊕ Fin Δ → Prop) [DecidablePred q] :
    (univ.filter q).card = (univ.filter fun w => q (Sum.inl w)).card +
      (univ.filter fun c => q (Sum.inr c)).card := by
  simp only [Finset.card_filter]; rw [Fintype.sum_sum_type]

end B3b
end Bridges

open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1

namespace Bridges

end Bridges

open Finset Matrix

namespace Bridges

end Bridges

namespace Bridges

end Bridges

namespace Bridges

end Bridges

namespace Bridges
open T8

end Bridges

end OverfullExplicit.Palette.Bridges
