import OverfullExplicit.CaoChen.Quartic
import Mathlib
import OverfullExplicit.Leaves.Circuits
import OverfullExplicit.Leaves.RepairA
import OverfullExplicit.Palette.Main2A
import OverfullExplicit.Assembly

/-!
# Final: the Vizing and balancing leaves of the root

`hV` (Vizing) and `hB` (balancing), used by the current headlines `FinalE99.overfull_explicit_99` and
`DN.one_factorization_94`.
-/

open OverfullExplicit
namespace OverfullExplicit.Final

open OverfullExplicit.AsmWrap in
theorem hV : Assembly.VizingThm := vizing_site

open OverfullExplicit.AsmWrap in
theorem hB : Assembly.BalanceThm := OverfullExplicit.Leaves.B1.B1.main

end OverfullExplicit.Final
