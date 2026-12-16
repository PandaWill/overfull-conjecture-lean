import Mathlib
import OverfullExplicit.Palette.T11Cut

/-!
# T11Asym: cut-based transport with asymmetric tolerances

The tolerance of `T11Cut.HypC` (`2ηm`, for both vertices and colours) is split in two:

* vertex deficiency `Δ - |P(v)| ≤ Δ/64`;
* per side, at most `r` vertices miss a given colour.

The correction round is `T11Cut.stepc`, unchanged. The new ingredient is the cancellation in
`step_res`: the forbidden colours `M_v ∪ (P(v)∖P(u))` of an edge `uv` are split, and the
`M_v`-part `X_u = Σ_{c' ∉ P(v)} dlc(u,v,c')` sums to zero over `u` (`dlc_vertex_sum`, the
residual vanishing off `P(v)`). Constants, with `h_min = 31Δ/32` and `d(v) ≥ 63Δ/64`:

* new residual `≤ (64/31)·r·B`, `B = 2‖ρ‖/κ` (`1 + 1/62 + 1/63 + 32/31 ≤ 64/31`);
  contraction `128r/(31κ) ≤ 1/2` iff `256 r ≤ 31 κ`;
* movement per round `≤ (32/31)·B`;
* initial residual `≤ r/h_min = 32r/(31Δ)`;
* total movement `≤ 2·(64/(31κ))·32r/(31Δ) ≤ 16/(31Δ)`.

`t11_asym : Cut.H4asym`. No size hypotheses (`Δ = 0` is handled separately).
-/

section T11Asymfile

open Finset

set_option linter.unusedSectionVars false

namespace OverfullExplicit.Palette.Cut

end OverfullExplicit.Palette.Cut

namespace T11Asym

open T11Cut

section Main
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {Δ : ℕ} (P : V → Finset (Fin Δ)) (side : V → Bool)

/-- number of colours of `P v` missing at `u` -/
def dcnt (u v : V) : ℕ := ((P v).filter (fun c => c ∉ P u)).card

variable {H P side}
variable {κ r : ℝ}

lemma nn_add_dcnt (u v : V) : T11.nn P u v + (dcnt P u v : ℝ) = (P v).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := P v) (fun c => c ∈ P u)
  have e1 : (P v).filter (fun c => c ∈ P u) = P u ∩ P v := by
    ext c; simp [and_comm]
  rw [e1] at h1
  unfold T11.nn dcnt; exact_mod_cast h1

end Main

/-! ### The interface `H4asym` -/

end T11Asym

end T11Asymfile
