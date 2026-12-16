import OverfullExplicit.Palette.T4FExp16
import OverfullExplicit.Palette.T4FSet

/-!
# Flow absorber on a palette setting with the Hall8 gadget (`μ = 16`)

As `T4FSet`, with `T4FExp16.t4F_export16`:
* `absF16_exists`: the `E4.AbsExport` with `μ = 16`, `B = max(78r, 18H, H+2r)`, `B_X = 5⌊2g⌋`,
  `n_R = 4N̂ + 54Hr` and **`P = (280N̂ + 1488Hr)/3`** (was `(388N̂ + 1920Hr)/3`);
* `ePF16 K g h u = (280K + 1488(K + (h+u)(g+u)))/3`;
* `fExpK16`, `fExpF16`, **`fExpA16`**: the glue's `FExpK`/`FExpF`/`FExpA` (`T4FSet`) with `μ = 16`, the same
  `eBF`, `eXF`, `eRF` and `ePF16`.  With `N̂ = (3/2)nA`, `Hr ≤ N̂ + H(1+g)`:
  `P ≤ 884 nA + 496 H(1+g)` (was `1154 nA + 640 H(1+g)`).
The lift lemmas (`lift_irr`, `lift_bal`, `deg_le`, `out_le`, `card_DA_tot`, `arc_premise`) are `T4FSet`'s.
-/

namespace OverfullExplicit.Palette.T4FSet16

open Finset OverfullExplicit.Palette.T8 OverfullExplicit.Palette.T4FCount OverfullExplicit.Palette.T4FExp
  OverfullExplicit.Palette.T4FExp16 OverfullExplicit.Palette.T4FSet
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {S : Setting V} {E : V → V → Prop} {C' : V → Fin S.Δ → Prop}

/-! ## The `AbsExport` -/
section Export
variable (hS : S.Sub E C') (hB : S.Bal E C') {g : ℝ} (hg : S.Dg E C' g) (hg0 : 0 ≤ g)
include hS hB hg hg0

/-- **the flow absorber's `AbsExport`** for a balanced reserve of degree `≤ g`: `μ = 16`,
`B = max(78r, 18H, H+2r)`, `B_X = 5⌊2g⌋`, `n_R = 4N̂ + 54Hr`, `P = (280N̂ + 1488Hr)/3`, for any
`H ≥ 1`, `N̂ ≥ N = #D-arcs` and `r ≥ ⌊N/H⌋ + ⌊g⌋`. -/
theorem absF16_exists (H r : ℕ) (hH : 1 ≤ H) (Nh : ℝ)
    (hN : (Fintype.card (DA (S.lift2 E C')) : ℝ) ≤ Nh)
    (hr : Fintype.card (DA (S.lift2 E C')) / H + ⌊g⌋₊ ≤ r) :
    ∃ X : E4.AbsExport S E C', X.μ = 16 ∧ X.B = (Bf H r : ℝ) ∧ X.BX = 5 * (⌊2 * g⌋₊ : ℝ) ∧
      X.nR = 4 * Nh + 54 * (H * r : ℝ) ∧ X.P = (280 * Nh + 1488 * (H * r : ℝ)) / 3 := by
  have hbal : ∀ x, dout (D := S.lift2 E C') x = din (D := S.lift2 E C') x := fun x =>
    (dout_eq x).trans ((lift_bal hS hB x).trans (din_eq x).symm)
  obtain ⟨c, hG, hold, hnew, hnW, hnR, hW⟩ := t4F_export16 lift_irr hbal H r ⌊g⌋₊ ⌊2 * g⌋₊ hH
    (deg_le hS hB hg hg0) (out_le hS hB hg hg0) hr cls (fun x => cls_lt x)
  refine ⟨E4.AbsExport.mk c 16 1 0 _ hG (by norm_num) (Bf H r) (5 * (⌊2 * g⌋₊ : ℝ))
      (4 * Nh + 54 * (H * r : ℝ)) ((280 * Nh + 1488 * (H * r : ℝ)) / 3) ?_ (by positivity) ?_ ?_ ?_ ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  · intro x
    have h := hold x
    unfold incC at h
    have h' : #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inl x) +
        #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inl x) ≤ 5 * ⌊2 * g⌋₊ := by
      convert h using 3 <;> (ext; simp only [mem_filter])
    exact_mod_cast h'
  · intro w
    have h := hnew w
    unfold incC at h
    have h' : #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.src a = Sum.inr w) +
        #(univ.filter fun a : DA (S.lift2 E C') ⊕ Fin c.nR => c.tgt a = Sum.inr w) ≤ Bf H r := by
      convert h using 3 <;> (ext; simp only [mem_filter])
    exact_mod_cast h'
  · rw [hnW]
    have : H + 2 * r ≤ Bf H r := by unfold Bf; omega
    exact_mod_cast this
  · have h1 : (2 * c.nR : ℝ) ≤ 8 * Fintype.card (DA (S.lift2 E C')) + 108 * (H * r : ℝ) := by
      exact_mod_cast hnR
    linarith
  · have e : ∑ q, (E4.ellT c q : ℝ) * E4.wt S c q =
        ((∑ q, ellK cls c q * #(univ.filter fun f => (Sum.inr q : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [e]
    have h1 : (2 * ((∑ q, ellK cls c q * #(univ.filter fun f => (Sum.inr q : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f) : ℕ) : ℝ))
        ≤ 558 * Fintype.card (DA (S.lift2 E C')) + 2976 * (H * r : ℝ) := by
      have hW' : 2 * ∑ q, ellK cls c q * #(univ.filter fun f => (Sum.inr q : DA (S.lift2 E C') ⊕ Fin c.nR) ∈ c.mem f)
          ≤ 558 * Fintype.card (DA (S.lift2 E C')) + 2976 * (H * r) := by
        convert hW using 6
      exact_mod_cast hW'
    linarith

end Export

/-! ## The export in `Δ` units -/
section Delta

/-- `P` coefficient: `(280K + 1488(K + (h₀+u)(g+u)))/3` -/
def ePF16 (K g h0 u : ℝ) : ℝ := (280 * K + 1488 * (K + (h0 + u) * (g + u))) / 3

/-- **the flow absorber's export in `Δ` units** (with the arc count `K`). -/
theorem fExpK16 (N : ℕ) (gD : ℕ → ℝ) (g K h0 : ℝ) (hh0 : 0 < h0) (hK : 0 ≤ K)
    (hg : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ gD Δ ∧ gD Δ ≤ g * Δ) :
    FExpK N gD K 16 (eBF K g h0 (1 / 2 ^ N)) (eXF g) (eRF K g h0 (1 / 2 ^ N)) (ePF16 K g h0 (1 / 2 ^ N)) := by
  intro V _ S E C' hΔ hV hS hB hDg hKt
  set u : ℝ := 1 / 2 ^ N with hu
  set D : ℝ := (S.Δ : ℝ) with hDdef
  have hD : (2 : ℝ) ^ N ≤ D := by rw [hDdef]; exact_mod_cast hΔ
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hD0 : 0 < D := lt_of_lt_of_le h2N hD
  have hu0 : 0 ≤ u := by positivity
  have huD : 1 ≤ u * D := by
    rw [hu, div_mul_eq_mul_div, one_mul, le_div_iff₀ h2N, one_mul]; exact hD
  obtain ⟨hg0, hgD⟩ := hg S.Δ hΔ
  set gv := gD S.Δ with hgv
  have hgD' : gv ≤ g * D := hgD
  set H : ℕ := ⌈h0 * D⌉₊ with hHdef
  have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
    rw [hHdef]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hHge : h0 * D ≤ H := Nat.le_ceil _
  have hHle : (H : ℝ) ≤ (h0 + u) * D := by
    have := Nat.ceil_lt_add_one (show 0 ≤ h0 * D by positivity); rw [← hHdef] at this; nlinarith
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  set Nh : ℝ := K * D ^ 2 with hNh
  have hN : (Fintype.card (DA (S.lift2 E C')) : ℝ) ≤ Nh := by
    have := card_DA_tot (S := S) (E := E) (C' := C')
    have h' : (Fintype.card (DA (S.lift2 E C')) : ℝ) ≤
        ((∑ v, (#(univ.filter fun w => E v w) + 2 * #(univ.filter fun k => C' v k)) : ℕ) : ℝ) := by
      exact_mod_cast this
    exact h'.trans hKt
  set r : ℕ := ⌈Nh / H⌉₊ + ⌊gv⌋₊ with hrdef
  have hNh0 : 0 ≤ Nh := by positivity
  have hr : Fintype.card (DA (S.lift2 E C')) / H + ⌊gv⌋₊ ≤ r := by
    rw [hrdef]
    refine Nat.add_le_add_right ?_ _
    have h1 : ((Fintype.card (DA (S.lift2 E C')) / H : ℕ) : ℝ) ≤ Nh / H :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right hN hHpos.le)
    have h2 : ((Fintype.card (DA (S.lift2 E C')) / H : ℕ) : ℝ) ≤ ((⌈Nh / H⌉₊ : ℕ) : ℝ) :=
      h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  obtain ⟨X, hμ, hBx, hBX, hnR, hP⟩ := absF16_exists hS hB hDg hg0 H r hH1 Nh hN hr
  -- the label count
  set R : ℝ := K / h0 + g + u with hR
  have hNH : Nh / H ≤ K / h0 * D := by
    calc Nh / H ≤ Nh / (h0 * D) := div_le_div_of_nonneg_left hNh0 (by positivity) hHge
      _ = K / h0 * D := by rw [hNh]; field_simp
  have hrle : (r : ℝ) ≤ Nh / H + 1 + gv := by
    rw [hrdef]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ Nh / H by positivity)
    have := Nat.floor_le hg0
    linarith
  have hrR : (r : ℝ) ≤ R * D := by
    rw [hR]; nlinarith
  have hHr : (H : ℝ) * r ≤ Nh + (h0 + u) * (g + u) * D ^ 2 := by
    have h1 : (H : ℝ) * r ≤ H * (Nh / H + 1 + gv) := mul_le_mul_of_nonneg_left hrle hHpos.le
    have h2 : (H : ℝ) * (Nh / H + 1 + gv) = Nh + H * (1 + gv) := by field_simp; ring
    have h3 : (H : ℝ) * (1 + gv) ≤ (h0 + u) * D * ((g + u) * D) :=
      mul_le_mul hHle (by nlinarith) (by positivity) (by positivity)
    nlinarith
  refine ⟨X, hμ, ?_, ?_, ?_, ?_⟩
  · rw [hBx]
    unfold Bf eBF
    push_cast
    have hm1 : 78 * R ≤ max (78 * R) (max (18 * (h0 + u)) (h0 + u + 2 * R)) := le_max_left _ _
    have hm2 : 18 * (h0 + u) ≤ max (78 * R) (max (18 * (h0 + u)) (h0 + u + 2 * R)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hm3 : h0 + u + 2 * R ≤ max (78 * R) (max (18 * (h0 + u)) (h0 + u + 2 * R)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    set Mx := max (78 * R) (max (18 * (h0 + u)) (h0 + u + 2 * R))
    refine max_le ?_ (max_le ?_ ?_)
    · calc (78 : ℝ) * r ≤ 78 * (R * D) := by linarith
        _ = (78 * R) * D := by ring
        _ ≤ Mx * D := mul_le_mul_of_nonneg_right hm1 hD0.le
    · calc (18 : ℝ) * H ≤ 18 * ((h0 + u) * D) := by linarith
        _ = (18 * (h0 + u)) * D := by ring
        _ ≤ Mx * D := mul_le_mul_of_nonneg_right hm2 hD0.le
    · calc (H : ℝ) + 2 * r ≤ (h0 + u) * D + 2 * (R * D) := by linarith
        _ = (h0 + u + 2 * R) * D := by ring
        _ ≤ Mx * D := mul_le_mul_of_nonneg_right hm3 hD0.le
  · rw [hBX]; unfold eXF
    have := Nat.floor_le (show 0 ≤ 2 * gv by positivity)
    linarith
  · rw [hnR]
    have e : eRF K g h0 u * D ^ 2 = 4 * Nh + 54 * (Nh + (h0 + u) * (g + u) * D ^ 2) := by
      rw [hNh]; unfold eRF; ring
    rw [e]; linarith
  · rw [hP]
    have e : ePF16 K g h0 u * D ^ 2 = (280 * Nh + 1488 * (Nh + (h0 + u) * (g + u) * D ^ 2)) / 3 := by
      rw [hNh]; unfold ePF16; ring
    rw [e]; linarith

theorem fExpA16 (N : ℕ) (gD : ℕ → ℝ) (g a h0 : ℝ) (hh0 : 0 < h0) (ha : 0 ≤ a)
    (hg : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ gD Δ ∧ gD Δ ≤ g * Δ) :
    FExpA N gD a 16 (eBF (3 / 2 * a) g h0 (1 / 2 ^ N)) (eXF g) (eRF (3 / 2 * a) g h0 (1 / 2 ^ N))
      (ePF16 (3 / 2 * a) g h0 (1 / 2 ^ N)) := by
  intro V _ S E C' hΔ hV hS hB hDg hA
  refine fExpK16 N gD g (3 / 2 * a) h0 hh0 (by positivity) hg V S E C' hΔ hV hS hB hDg ?_
  rw [arc_premise hB]
  nlinarith

end Delta

end

end OverfullExplicit.Palette.T4FSet16
