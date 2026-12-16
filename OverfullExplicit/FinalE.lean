import OverfullExplicit.AssemblyE
import OverfullExplicit.Final
import OverfullExplicit.Palette.MainE
import OverfullExplicit.Palette.NumEB

/-!
# The direct-partition root: the palette bridge `palTolEs_of_palE`

`palTolEs_of_palE` turns a `Δ`-unit branch palette (`Cut.PalE`) into the root's `PalTolEs`; it is
used by the overfull headline `FinalE99.overfull_explicit_99`.
-/

namespace OverfullExplicit.FinalE

open OverfullExplicit.AsmWrap OverfullExplicit.AsmWrap.Assembly
open OverfullExplicit.Partition.EPart (θk x0k)

/-- **The palette root from the palette assembly**: the four branch palettes come from
`main_E` (absorber `AbsE`, reserve `ResE`, E2's `t11_supp`, G's packing). -/
theorem palTolEs_of_palE {N : ℕ} {δ τ γ s : ℝ} (h : OverfullExplicit.Palette.Cut.PalE N δ τ γ s) :
    PalTolEs N δ τ γ s :=
  fun V _ _ H _ Δ P bip side hN hV hbip hcut hW hP hcol => h V H Δ P bip side hN hV hbip hcut hW hP hcol

end OverfullExplicit.FinalE
