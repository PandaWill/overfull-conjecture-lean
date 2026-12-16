import OverfullExplicit.Palette.Main2A
import OverfullExplicit.Palette.T9GGraph
import OverfullExplicit.Palette.T11Supp
import OverfullExplicit.Palette.T10B

/-!
# The palette assembly in `Δ` units

* `Cut.ShoreCutΔ`, `Cut.PalE N δ τ γ s`: the palette theorem in `Δ` units (the text of the root's
  `PalTolEs`).
* **Abstract interfaces** for the components:
  - `Cut.AbsE N δ τ γ s gD rV rC rT` — the absorber (E4 with F's routing inside);
  - `Cut.T4FProp μ ok B dX NR NF` — F's replacement of `t4_deg` (what E4 consumes);
  - `Cut.ResE N δ γ gD g0 θ` — the reserve with the sample `D₀ ⊆ D`.
* `Pal.t9wAtG`: G's packing (`T9G.t9_windowG`) on `G⁺` with arbitrary windows (G2).
* `Pal.expCut_D`: the expansion of the leftover in `Δ` units (small shores by the minimum degree,
  large ones by the cut `τΔ²` minus the deleted edges, the smaller shore `≤ sΔ/2`).
* `Pal.main_E`: `Cut.PalE N δ τ γ s` from `AbsE`, `ResE`, E2's `H4supp`, G's packing and the
  window cover `cover_trans_win` (T12 over `D₀`), under the numerics `NumE`.
-/

namespace OverfullExplicit.Palette.Cut

open Finset

variable {V : Type} [Fintype V]

open Classical in
/-- the shore cut in `Δ` units (= the root's `ShoreCutD`) -/
def ShoreCutΔ (H : SimpleGraph V) (bip : Bool) (side : V → Bool) (Δ τ : ℝ) : Prop :=
  ∀ X ⊆ CovW bip side, Δ / 4 ≤ X.card → Δ / 4 ≤ (CovW bip side \ X).card →
    τ * Δ ^ 2 ≤ eC H X (CovW bip side \ X)

/-- **The palette theorem in `Δ` units** (text of the root's `PalTolEs`). -/
def PalE (N : ℕ) (δ τ γ s : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ →
    (bip → ∀ u v, H.Adj u v → side u ≠ side v) →
    ShoreCutΔ H bip side Δ τ →
    ((CovW bip side).card : ℝ) ≤ s * Δ →
    (∀ v, (P v).card = H.degree v ∧ (Δ : ℝ) ≤ (P v).card + δ * Δ) →
    (∀ c, if bip then {v | side v ∧ c ∈ P v}.ncard = {v | side v = false ∧ c ∈ P v}.ncard ∧
        ({v | side v ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ ∧
        ({v | side v = false ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ
      else Even {v | c ∈ P v}.ncard ∧ ({v | c ∉ P v}.ncard : ℝ) ≤ γ * Δ) →
    ∃ f : V → V → Fin Δ, (∀ u v, H.Adj u v → f u v = f v u) ∧
      (∀ u v w, H.Adj u v → H.Adj u w → f u v = f u w → v = w) ∧
      ∀ v c, c ∈ P v ↔ ∃ w, H.Adj v w ∧ f v w = c

open Bridges.Pal (Bal Dec Dg)

open Classical in
/-- the total arc count of a reserve: ordered vertex pairs plus vertex–colour pairs -/
noncomputable def arcs {V : Type} [Fintype V] {Δ : ℕ} (De : V → V → Prop) (Dc : V → Fin Δ → Prop) : ℝ :=
  ((Finset.univ.filter fun p : V × V => De p.1 p.2).card +
    (Finset.univ.filter fun q : V × Fin Δ => Dc q.1 q.2).card : ℝ)

/-- `AbsEB` with the reserve's total arc count `arcs De Dc ≤ nA Δ` as a further hypothesis. -/
def AbsEBn (N : ℕ) (δ τ γ s : ℝ) (gD nA rV rC rT : ℕ → ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ →
    (bip → ∀ u v, H.Adj u v → side u ≠ side v) →
    ShoreCutΔ H bip side Δ τ → ((CovW bip side).card : ℝ) ≤ s * Δ →
    Bal bip side H.Adj (fun v c => c ∈ P v) →
    (∀ v, (P v).card = H.degree v ∧ (Δ : ℝ) ≤ (P v).card + δ * Δ) →
    (∀ c, (({v | (bip → side v) ∧ c ∉ P v}.ncard : ℕ) : ℝ) ≤ γ * Δ ∧
      (({v | (bip → side v = false) ∧ c ∉ P v}.ncard : ℕ) : ℝ) ≤ γ * Δ) →
    ∀ (De : V → V → Prop) (Dc : V → Fin Δ → Prop),
    (∀ u v, De u v → De v u ∧ H.Adj u v) → (∀ v c, Dc v c → c ∈ P v) → Dg De Dc (gD Δ) →
    Bal bip side De Dc → arcs De Dc ≤ nA Δ →
    ∃ (Re : V → V → Prop) (Rc : V → Fin Δ → Prop),
    (∀ u v, Re u v → Re v u ∧ H.Adj u v ∧ ¬ De u v) ∧ (∀ v c, Rc v c → c ∈ P v ∧ ¬ Dc v c) ∧
    Bal bip side Re Rc ∧
    (∀ v, ({w | Re v w}.ncard + {c | Rc v c}.ncard : ℝ) ≤ rV Δ) ∧
    (∀ c, ({v | Rc v c}.ncard : ℝ) ≤ rC Δ) ∧
    ({p : V × V | Re p.1 p.2}.ncard : ℝ) ≤ rT Δ ∧
    ∀ (Je : V → V → Prop) (Jc : V → Fin Δ → Prop), (∀ u v, Je u v → Je v u ∧ De u v) →
      (∀ v c, Jc v c → Dc v c) → Bal bip side Je Jc →
      Dec (fun u v => Re u v ∨ Je u v) (fun v c => Rc v c ∨ Jc v c)

end OverfullExplicit.Palette.Cut

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section MainECut
open Cut
open scoped Classical
variable {V : Type} [Fintype V]

/-- **Expansion of the leftover in `Δ` units**: shores `< Δ/4` by the minimum degree `d0` of `H0`,
shores `≥ Δ/4` by the cut `τΔ²` minus twice the deleted size `T` (the smaller shore `≤ sΔ/2`). -/
lemma expCut_D (H H0 : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel H0.Adj] (bip : Bool)
    (side : V → Bool) (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v)
    (hsub : ∀ u v, H0.Adj u v → H.Adj u v) (Δ τ s κ d0 T : ℝ) (hκ0 : 0 ≤ κ)
    (hW : ((CovW bip side).card : ℝ) ≤ s * Δ) (hcut : ShoreCutΔ H bip side Δ τ)
    (hmin0 : ∀ v, d0 ≤ H0.degree v)
    (htot : (((univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ ¬ H0.Adj p.1 p.2).card : ℕ) : ℝ) ≤ T)
    (hbig : κ * (s * Δ / 2) + T ≤ τ * Δ ^ 2) (hsmall : κ + Δ / 4 ≤ d0) :
    ExpCut H0 bip side κ := by
  classical
  have hbip0 : bip = true → ∀ u v, H0.Adj u v → side u ≠ side v :=
    fun hb u v h => hbip hb u v (hsub u v h)
  have hsumdel : ∑ p : V × Bool, ((univ.filter fun y => H.Adj p.1 y ∧ ¬ H0.Adj p.1 y).card : ℝ) ≤ 2 * T := by
    have e : (univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ ¬ H0.Adj p.1 p.2).card =
        ∑ v, (univ.filter fun y => H.Adj v y ∧ ¬ H0.Adj v y).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    have e' : (((univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ ¬ H0.Adj p.1 p.2).card : ℕ) : ℝ) =
        ∑ v, ((univ.filter fun y => H.Adj v y ∧ ¬ H0.Adj v y).card : ℝ) := by rw [e]; push_cast; rfl
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [sum_add_distrib, ← e']
    linarith
  intro X hX
  set Y := CovW bip side \ X with hY
  have hXY : (X.card : ℝ) + Y.card = (CovW bip side).card := by
    have := card_sdiff_add_card_eq_card hX
    rw [hY]; push_cast [← this]; ring
  have hX0 : (0 : ℝ) ≤ X.card := by positivity
  have hY0 : (0 : ℝ) ≤ Y.card := by positivity
  by_cases hXs : Δ / 4 ≤ X.card
  · by_cases hYs : Δ / 4 ≤ Y.card
    · have h1 : τ * Δ ^ 2 ≤ (eC H X Y : ℝ) := hcut X hX hXs hYs
      have h2 : min (X.card : ℝ) (Y.card : ℝ) ≤ s * Δ / 2 := by
        rcases le_total (X.card : ℝ) Y.card with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      have h3 : κ * min (X.card : ℝ) (Y.card : ℝ) ≤ κ * (s * Δ / 2) :=
        mul_le_mul_of_nonneg_left h2 hκ0
      -- the cut loses at most the deleted degree of either shore; together `≤ 2T`
      have h4 := eC_del2 H H0 X Y
      have h4' := eC_del2 H H0 Y X
      rw [eC_comm H Y X, eC_comm H0 Y X] at h4'
      have hXYd : Disjoint X Y := by rw [hY]; exact Finset.disjoint_sdiff
      have h5 : ∑ p ∈ X, ((univ.filter fun y => H.Adj p.1 y ∧ ¬ H0.Adj p.1 y).card : ℝ) +
          ∑ p ∈ Y, ((univ.filter fun y => H.Adj p.1 y ∧ ¬ H0.Adj p.1 y).card : ℝ) ≤ 2 * T := by
        rw [← Finset.sum_union hXYd]
        refine le_trans ?_ hsumdel
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      linarith
    · push Not at hYs
      have hYW : Y ⊆ CovW bip side := sdiff_subset
      have h1 := small_shore H0 bip side hbip0 d0 hmin0 Y hYW
      have hYY : CovW bip side \ Y = X := by rw [hY, Finset.sdiff_sdiff_eq_self hX]
      rw [hYY, eC_comm] at h1
      have h2 : κ * min (X.card : ℝ) (Y.card : ℝ) ≤ κ * Y.card :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hκ0
      have h3 : κ * (Y.card : ℝ) ≤ (Y.card : ℝ) * (d0 - Y.card) := by
        have : κ ≤ d0 - Y.card := by linarith
        nlinarith
      linarith
  · push Not at hXs
    have h1 := small_shore H0 bip side hbip0 d0 hmin0 X hX
    have h2 : κ * min (X.card : ℝ) (Y.card : ℝ) ≤ κ * X.card :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hκ0
    have h3 : κ * (X.card : ℝ) ≤ (X.card : ℝ) * (d0 - X.card) := by
      have : κ ≤ d0 - X.card := by linarith
      nlinarith
    linarith

/-- **the automatic cut** in the cover: a vertex of `X` has at most `|X ∩ opposite copy|` cover
neighbours inside `X`, so `e(X, W∖X) ≥ |X|(d - |X|/2)` -/
lemma small_shore2 (H : SimpleGraph V) [DecidableRel H.Adj] (bip : Bool) (side : V → Bool)
    (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v) (d : ℝ)
    (hd : ∀ v, d ≤ H.degree v) (X : Finset (V × Bool)) (hX : X ⊆ CovW bip side) :
    (X.card : ℝ) * (d - X.card / 2) ≤ eC H X (CovW bip side \ X) := by
  classical
  rw [eC_eq_sum]
  push_cast
  set a : ℕ := (X.filter fun q => q.2 = true).card with ha
  set b : ℕ := (X.filter fun q => q.2 = false).card with hb
  have hab : a + b = X.card := by
    rw [ha, hb, ← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨x, bb⟩; cases bb <;> simp
    · rw [Finset.disjoint_filter]; intro q _ h1 h2; rw [h1] at h2; exact absurd h2 (by simp)
  set f : V × Bool → ℕ := fun p => (X.filter fun q => q.2 ≠ p.2).card with hf
  have key : ∀ p ∈ X, d - f p ≤ (((CovW bip side \ X).filter fun q => CovAdj H p q).card : ℝ) := by
    intro p hp
    have h1 := covDeg H bip side hbip p (hX hp)
    have h2 : ((CovW bip side).filter fun q => CovAdj H p q) ⊆
        ((CovW bip side \ X).filter fun q => CovAdj H p q) ∪ (X.filter fun q => q.2 ≠ p.2) := by
      intro q hq
      simp only [mem_filter, mem_union, mem_sdiff] at hq ⊢
      by_cases h : q ∈ X
      · exact Or.inr ⟨h, fun e => hq.2.2 e.symm⟩
      · exact Or.inl ⟨⟨hq.1, h⟩, hq.2⟩
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 : (H.degree p.1 : ℝ) ≤ (((CovW bip side \ X).filter fun q => CovAdj H p q).card : ℝ) +
        (f p : ℝ) := by
      exact_mod_cast h1.trans h3
    have := hd p.1
    linarith
  have hfs : ∑ p ∈ X, (f p : ℝ) = 2 * (a : ℝ) * b := by
    have e1 : ∀ p ∈ X, (f p : ℝ) = if p.2 = true then (b : ℝ) else (a : ℝ) := by
      intro p _
      rcases hp2 : p.2 with _ | _
      · simp only [hf, hp2, Bool.false_eq_true, if_false, ha]
        congr 2; ext ⟨x, bb⟩; cases bb <;> simp
      · simp only [hf, hp2, if_true, hb]
        congr 2; ext ⟨x, bb⟩; cases bb <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have e2 : (X.filter fun p => ¬ p.2 = true) = X.filter fun q => q.2 = false := by
      ext q; simp
    rw [e2, ← ha, ← hb]; ring
  have hX2 : 2 * (a : ℝ) * b ≤ (X.card : ℝ) ^ 2 / 2 := by
    have : ((a + b : ℕ) : ℝ) = X.card := by exact_mod_cast hab
    push_cast at this
    rw [← this]; nlinarith [sq_nonneg ((a : ℝ) - b)]
  calc (X.card : ℝ) * (d - X.card / 2) ≤ ∑ p ∈ X, (d - (f p : ℝ)) := by
        rw [Finset.sum_sub_distrib, hfs, sum_const, nsmul_eq_mul]; nlinarith
    _ ≤ _ := sum_le_sum key

/-- **Expansion of the leftover, automatic form**: with minimum degree `d0` of `H0` and covers of
`≤ sΔ` vertices, `κ = d0 - sΔ/4` (the smaller shore is `≤ sΔ/2`), or the
cut form of `expCut_D`. -/
lemma expCut_D2 (H0 : SimpleGraph V) [DecidableRel H0.Adj] (bip : Bool)
    (side : V → Bool) (hbip0 : bip = true → ∀ u v, H0.Adj u v → side u ≠ side v) (Δ s κ d0 : ℝ)
    (hκ0 : 0 ≤ κ) (hW : ((CovW bip side).card : ℝ) ≤ s * Δ)
    (hmin0 : ∀ v, d0 ≤ H0.degree v) (hauto : κ + s * Δ / 4 ≤ d0) :
    ExpCut H0 bip side κ := by
  classical
  intro X hX
  set Y := CovW bip side \ X with hY
  have hXY : (X.card : ℝ) + Y.card = (CovW bip side).card := by
    have := card_sdiff_add_card_eq_card hX
    rw [hY]; push_cast [← this]; ring
  have hX0 : (0 : ℝ) ≤ X.card := by positivity
  have hY0 : (0 : ℝ) ≤ Y.card := by positivity
  rcases le_total (X.card : ℝ) Y.card with h | h
  · rw [min_eq_left h]
    have h1 := small_shore2 H0 bip side hbip0 d0 hmin0 X hX
    have hXs : (X.card : ℝ) ≤ s * Δ / 2 := by linarith
    have : κ ≤ d0 - X.card / 2 := by linarith
    nlinarith
  · rw [min_eq_right h]
    have hYW : Y ⊆ CovW bip side := sdiff_subset
    have h1 := small_shore2 H0 bip side hbip0 d0 hmin0 Y hYW
    have hYY : CovW bip side \ Y = X := by rw [hY, Finset.sdiff_sdiff_eq_self hX]
    rw [hYY, eC_comm] at h1
    have hYs : (Y.card : ℝ) ≤ s * Δ / 2 := by linarith
    have : κ ≤ d0 - Y.card / 2 := by linarith
    nlinarith

end MainECut
end Pal
end OverfullExplicit.Palette.Bridges

namespace OverfullExplicit.Palette.Bridges
open Finset
namespace Pal
section MainEAsm
open Cut
open scoped Classical

/-- the window bound is monotone in the number of windows -/
lemma WbG_mono_n (D Dw : ℝ) {n n' : ℝ} (hn : 0 ≤ n) (h : n ≤ n') :
    T9G.WbG D Dw n ≤ T9G.WbG D Dw n' := by
  unfold T9G.WbG
  have : Real.log (4 * (n + 1)) ≤ Real.log (4 * (n' + 1)) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

/-- **The numerics of the palette at one `Δ`** (`κ` the transport's expansion): reserve `gD`,
sample `g0`, coverage `θ`, absorber `rV, rC, rT` (absolute counts). -/
structure NumE (Δ : ℕ) (δ τ γ s gD g0 θ rV rC rT κ : ℝ) : Prop where
  Δ80 : 2 ^ 80 ≤ Δ
  gD0 : 0 ≤ gD
  g00 : 0 ≤ g0
  rV0 : 0 ≤ rV
  hκ0 : 0 < κ
  /-- the expansion: by the cut (shores `≥ Δ/4`) or automatically (`κ = d0 - sΔ/4`) -/
  hexp : (κ * (s * Δ / 2) + (3 * Δ * gD + rT) ≤ τ * (Δ : ℝ) ^ 2 ∧
      κ + Δ / 4 ≤ (1 - δ) * Δ - (gD + rV) / 2) ∨ κ + s * Δ / 4 ≤ (1 - δ) * Δ - (gD + rV) / 2
  hδ0 : 0 ≤ δ + (gD + rV) / 2 / Δ
  hδ1 : δ + (gD + rV) / 2 / Δ ≤ 4 / 25
  h3r : 3 * (γ * Δ + gD + rC) < κ
  hmv : 2 * (γ * Δ + gD + rC) ≤ (1 - 2 * (δ + (gD + rV) / 2 / Δ)) * (κ - 3 * (γ * Δ + gD + rC))
  hup : κ - (γ * Δ + gD + rC) ≤ 2 * (1 - 2 * (δ + (gD + rV) / 2 / Δ)) * (κ - 3 * (γ * Δ + gD + rC))
  hθ : 0 < θ
  hcov : 16 * T9G.WbG (Δ : ℝ) g0 (16 * (Δ : ℝ) ^ 2) ≤ θ

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

end MainEAsm
end Pal
end OverfullExplicit.Palette.Bridges
