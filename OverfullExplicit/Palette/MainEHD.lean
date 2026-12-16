import OverfullExplicit.Palette.MainEH

/-!
# The packing reserve's palette for dense cells

Copies of `Cut.ResEnW`, `Pal.main_EnW`, `ResNumH` and `resEnW_of` (`MainEH`) for cells with
`|V| ≤ 2Δ + 2`: the reserve's arc count is `(4/3)(p·(3/2)(2Δ + 2)Δ + pΔ²/100)`, i.e. coefficient
`(4/3)(3.0075 + .01) = 4.0233` for `Δ ≥ 400`, against `(4/3)(4.5 + .01) = 6.0133` for `|V| < 3Δ`.
`Cut.PalED` is the palette for dense cells (`PalE` gives it).
-/

namespace OverfullExplicit.Palette.Cut

open Finset
open Bridges.Pal (Bal Dec Dg)

/-- **The palette theorem for dense cells** (`PalE` with `|V| ≤ 2Δ + 2`) -/
def PalED (N : ℕ) (δ τ γ s : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ → (Fintype.card V : ℝ) ≤ 2 * Δ + 2 →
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

open Classical in
/-- **the packing reserve for dense cells** (`|V| ≤ 2Δ + 2`) in `Δ` units: as `ResEnC`, given an expansion `κ` with the first transport's
numerics, with the restricted window bound `gW`. -/
def ResEnWD (N : ℕ) (δ τ γ s : ℝ) (gD g0 θ gW nA : ℕ → ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ → (Fintype.card V : ℝ) ≤ 2 * Δ + 2 →
    (bip → ∀ u v, H.Adj u v → side u ≠ side v) →
    ShoreCutΔ H bip side Δ τ → ((CovW bip side).card : ℝ) ≤ s * Δ →
    Bal bip side H.Adj (fun v c => c ∈ P v) →
    (∀ v, (P v).card = H.degree v ∧ (Δ : ℝ) ≤ (P v).card + δ * Δ) →
    (∀ c, (({v | (bip → side v) ∧ c ∉ P v}.ncard : ℕ) : ℝ) ≤ γ * Δ ∧
      (({v | (bip → side v = false) ∧ c ∉ P v}.ncard : ℕ) : ℝ) ≤ γ * Δ) →
    ∀ κ : ℝ, 0 < κ →
    ((κ * (s * Δ / 2) ≤ τ * (Δ : ℝ) ^ 2 ∧ κ + Δ / 4 ≤ (1 - δ) * Δ) ∨ κ + s * Δ / 4 ≤ (1 - δ) * Δ) →
    0 ≤ δ → δ ≤ 4 / 25 → 3 * (γ * Δ) < κ → 2 * (γ * Δ) ≤ (1 - 2 * δ) * (κ - 3 * (γ * Δ)) →
    κ - γ * Δ ≤ 2 * (1 - 2 * δ) * (κ - 3 * (γ * Δ)) →
    ∃ (De : V → V → Prop) (Dc : V → Fin Δ → Prop) (De0 : V → V → Prop) (Dc0 : V → Fin Δ → Prop),
    (∀ u v, De u v → De v u ∧ H.Adj u v) ∧ (∀ v c, Dc v c → c ∈ P v) ∧ Dec De Dc ∧
    Dg De Dc (gD Δ) ∧
    (∀ u v, De0 u v → De0 v u ∧ De u v) ∧ (∀ v c, Dc0 v c → Dc v c) ∧ Dg De0 Dc0 (g0 Δ) ∧
    (∀ u v, H.Adj u v → θ Δ ≤ {c | Dc0 u c ∧ Dc0 v c}.ncard) ∧
    (∀ v c, c ∈ P v → θ Δ ≤ {u | De0 v u ∧ Dc0 u c}.ncard) ∧
    arcs De Dc ≤ nA Δ ∧
    ∀ a z, (((univ.filter fun b => Bridges.Pal.PD De0 Dc0 s(b, z) ∧ T10.Alw H P a b z) :
      Finset (V ⊕ Fin Δ)).card : ℝ) ≤ gW Δ

end OverfullExplicit.Palette.Cut

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section MainEWD
open Cut
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

set_option maxHeartbeats 0 in
/-- **The palette theorem with the packing reserve for dense cells** (`Δ` units, `|V| ≤ 2Δ + 2`): from the absorber `AbsEBn`, the
reserve `ResEnW` (restricted windows `≤ gW`), E2 (`H4supp`), G's packing over the restricted windows and
T12 over them, under `NumE` with `gW` in the window slot. -/
theorem main_EnWD (N : ℕ) (δ τ γ s : ℝ) (gD g0 θ gW nA rV rC rT : ℕ → ℝ)
    (hA : AbsEBn N δ τ γ s gD nA rV rC rT) (hR : ResEnWD N δ τ γ s gD g0 θ gW nA) (hT : H4supp)
    (hδ : 0 ≤ δ) (hrC : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ rC Δ) (hrT : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ rT Δ)
    (hnum : ∀ Δ : ℕ, 2 ^ N ≤ Δ → ∃ κ, NumE Δ δ τ γ s (gD Δ) (gW Δ) (θ Δ) (rV Δ) (rC Δ) (rT Δ) κ) :
    PalED N δ τ γ s := by
  intro V _ _ H _ Δ P bip side hN hV3 hV2 hbip hcut hW hprop hcol
  classical
  obtain ⟨κ, hK⟩ := hnum Δ hN
  have hΔ80 : (2 : ℝ) ^ 80 ≤ Δ := by exact_mod_cast hK.Δ80
  have hΔR : (0 : ℝ) < Δ := lt_of_lt_of_le (by positivity) hΔ80
  have hΔpos : 0 < Δ := by exact_mod_cast hΔR
  set gd := gD Δ with hgd
  set rv := rV Δ with hrv
  set rc := rC Δ with hrc
  set rt := rT Δ with hrt
  obtain ⟨hBal, hmiss⟩ := bal_of_hyps2 H P bip side (γ * Δ) (fun v => (hprop v).1) hcol
  -- the reserve and its sample
  -- the first transport's numerics (on the cell, before any removal)
  have hrc0 := hrC Δ hN
  have hrt0 := hrT Δ hN
  have hΔR' : (0 : ℝ) < Δ := lt_of_lt_of_le (by positivity) (show (2 : ℝ) ^ 80 ≤ Δ by exact_mod_cast hK.Δ80)
  have hgr : 0 ≤ (gd + rv) / 2 / Δ := div_nonneg (by linarith [hK.gD0, hK.rV0]) hΔR'.le
  have hδδ1 : δ ≤ δ + (gd + rv) / 2 / Δ := by linarith
  have hγr : γ * Δ ≤ γ * Δ + gd + rc := by linarith [hK.gD0]
  have ht1 : 17 / 25 ≤ 1 - 2 * (δ + (gd + rv) / 2 / Δ) := by linarith [hK.hδ1]
  have hk3 : 0 ≤ κ - 3 * (γ * Δ + gd + rc) := by linarith [hK.h3r]
  have hexpR : (κ * (s * Δ / 2) ≤ τ * (Δ : ℝ) ^ 2 ∧ κ + Δ / 4 ≤ (1 - δ) * Δ) ∨
      κ + s * Δ / 4 ≤ (1 - δ) * Δ := by
    rcases hK.hexp with ⟨h1, h2⟩ | h
    · left; constructor
      · nlinarith [hK.gD0]
      · linarith [hK.gD0, hK.rV0]
    · right; linarith [hK.gD0, hK.rV0]
  have hmvR : 2 * (γ * Δ) ≤ (1 - 2 * δ) * (κ - 3 * (γ * Δ)) := by
    have := hK.hmv
    have e1 : (1 - 2 * (δ + (gd + rv) / 2 / Δ)) * (κ - 3 * (γ * Δ + gd + rc)) ≤
        (1 - 2 * δ) * (κ - 3 * (γ * Δ)) :=
      mul_le_mul (by linarith) (by linarith) hk3 (by linarith)
    linarith
  have hupR : κ - γ * Δ ≤ 2 * (1 - 2 * δ) * (κ - 3 * (γ * Δ)) := by
    have := hK.hup
    have e1 : 2 * (1 - 2 * (δ + (gd + rv) / 2 / Δ)) * (κ - 3 * (γ * Δ)) ≤
        2 * (1 - 2 * δ) * (κ - 3 * (γ * Δ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [hK.h3r])
    have e2 : 2 * (1 - 2 * (δ + (gd + rv) / 2 / Δ)) * (κ - 3 * (γ * Δ + gd + rc)) - (κ - (γ * Δ + gd + rc))
        ≤ 2 * (1 - 2 * (δ + (gd + rv) / 2 / Δ)) * (κ - 3 * (γ * Δ)) - (κ - γ * Δ) := by
      nlinarith
    linarith
  obtain ⟨De, Dc, De0, Dc0, hDe, hDc, hDec, hDg, hDe0, hDc0, hDg0, hcov1, hcov2, hArc, hWR⟩ :=
    hR V H Δ P bip side hN hV3 hV2 hbip hcut hW hBal hprop hmiss κ hK.hκ0 hexpR hδ
      (by linarith [hK.hδ1]) (by linarith [hK.h3r]) hmvR hupR
  -- the absorber
  obtain ⟨Re, Rc, hRe, hRc, hBalR, hRdV, hRdC, hRtot, habs⟩ :=
    hA V H Δ P bip side hN hV3 hbip hcut hW hBal hprop hmiss De Dc hDe hDc hDg
      (dec_bal H hDec hDe hbip) hArc
  -- the leftover graph
  set E0 : V → V → Prop := fun u v => H.Adj u v ∧ ¬ De u v ∧ ¬ Re u v with hE0def
  have hE0s : ∀ u v, E0 u v → E0 v u := by
    intro u v h
    exact ⟨h.1.symm, fun h' => h.2.1 (hDe v u h').1, fun h' => h.2.2 (hRe v u h').1⟩
  have hE0i : ∀ u, ¬ E0 u u := fun u h => H.loopless.irrefl _ h.1
  set H0 : SimpleGraph V := SimpleGraph.fromRel E0 with hH0def
  have hH0 : ∀ u v, H0.Adj u v ↔ E0 u v := H0adj_iff E0 hE0s hE0i
  set P0 : V → Finset (Fin Δ) := fun v => (P v).filter (fun c => ¬ Dc v c ∧ ¬ Rc v c) with hP0def
  have hsub : ∀ u v, H0.Adj u v → H.Adj u v := fun u v h => ((hH0 u v).mp h).1
  set δ0 : ℝ := (gd + rv) / 2 with hδ0def
  have hBalD' : Bal bip side De Dc := dec_bal H hDec hDe hbip
  -- balance halves the degrees: `#De v = #Dc v ≤ gD/2`, `#Re v = #Rc v ≤ rV/2`
  have hDh : ∀ v, ((univ.filter fun y => De v y).card : ℝ) ≤ gd / 2 ∧
      ((univ.filter fun c => Dc v c).card : ℝ) ≤ gd / 2 := by
    intro v
    have d1 := hDg.1 v
    have e := hBalD'.1 v
    rw [T2.ncard_filter, T2.ncard_filter] at d1 e
    have e' : ((univ.filter fun y => De v y).card : ℝ) = (univ.filter fun c => Dc v c).card := by
      exact_mod_cast e
    constructor <;> linarith
  have hRh : ∀ v, ((univ.filter fun y => Re v y).card : ℝ) ≤ rv / 2 ∧
      ((univ.filter fun c => Rc v c).card : ℝ) ≤ rv / 2 := by
    intro v
    have d1 := hRdV v
    have e := hBalR.1 v
    rw [T2.ncard_filter, T2.ncard_filter] at d1 e
    have e' : ((univ.filter fun y => Re v y).card : ℝ) = (univ.filter fun c => Rc v c).card := by
      exact_mod_cast e
    constructor <;> linarith
  have hDdel : ∀ x, ((univ.filter fun y => H.Adj x y ∧ ¬ H0.Adj x y).card : ℝ) ≤ δ0 := by
    intro x
    have hsubset : (univ.filter fun y => H.Adj x y ∧ ¬ H0.Adj x y) ⊆
        (univ.filter fun y => De x y) ∪ (univ.filter fun y => Re x y) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
      obtain ⟨h1, h2⟩ := hy
      rw [hH0] at h2
      by_contra hcon
      push Not at hcon
      exact h2 ⟨h1, hcon.1, hcon.2⟩
    have c1 := (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
    have d1 := (hDh x).1
    have d2 := (hRh x).1
    have e1 : (((univ.filter fun y => H.Adj x y ∧ ¬ H0.Adj x y).card : ℕ) : ℝ) ≤
        (univ.filter fun y => De x y).card + (univ.filter fun y => Re x y).card := by exact_mod_cast c1
    rw [hδ0def]; linarith
  -- total deleted size
  have hDtot : (((univ.filter fun p : V × V => De p.1 p.2).card : ℕ) : ℝ) ≤ 3 * Δ * gd := by
    have h1 : (univ.filter fun p : V × V => De p.1 p.2).card = ∑ v, (univ.filter fun w => De v w).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    have h2 : ∀ v, ((univ.filter fun w => De v w).card : ℝ) ≤ gd := by
      intro v
      have d1 := hDg.1 v
      rw [T2.ncard_filter, T2.ncard_filter] at d1
      have : (0 : ℝ) ≤ (univ.filter fun c => Dc v c).card := Nat.cast_nonneg _
      linarith
    rw [h1]; push_cast
    calc ∑ v, ((univ.filter fun w => De v w).card : ℝ) ≤ ∑ _v : V, gd := sum_le_sum fun v _ => h2 v
      _ = Fintype.card V * gd := by simp
      _ ≤ 3 * Δ * gd := mul_le_mul_of_nonneg_right hV3.le hK.gD0
  have hRtot' : (((univ.filter fun p : V × V => Re p.1 p.2).card : ℕ) : ℝ) ≤ rt := by
    have := hRtot; rw [T2.ncard_filter] at this; exact this
  have hdtot : (((univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ ¬ H0.Adj p.1 p.2).card : ℕ) : ℝ) ≤
      3 * Δ * gd + rt := by
    have hs : (univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ ¬ H0.Adj p.1 p.2) ⊆
        (univ.filter fun p : V × V => De p.1 p.2) ∪ (univ.filter fun p : V × V => Re p.1 p.2) := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
      obtain ⟨h1, h2⟩ := hp
      rw [hH0] at h2
      by_contra hcon
      push Not at hcon
      exact h2 ⟨h1, hcon.1, hcon.2⟩
    have c1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have c2 : (((univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ ¬ H0.Adj p.1 p.2).card : ℕ) : ℝ) ≤
        ((univ.filter fun p : V × V => De p.1 p.2).card : ℕ) +
        ((univ.filter fun p : V × V => Re p.1 p.2).card : ℕ) := by exact_mod_cast c1
    linarith
  -- minimum degree of the leftover
  have hmin0 : ∀ v, (1 - δ) * Δ - δ0 ≤ H0.degree v := by
    intro v
    have h1 : (1 - δ) * Δ ≤ H.degree v := by
      have := (hprop v).2; have e : ((P v).card : ℝ) = H.degree v := by exact_mod_cast (hprop v).1
      linarith
    have h2 := hDdel v
    have hs : univ.filter (H.Adj v) ⊆ univ.filter (H0.Adj v) ∪
        univ.filter (fun y => H.Adj v y ∧ ¬ H0.Adj v y) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
      by_cases h : H0.Adj v y
      · exact Or.inl h
      · exact Or.inr ⟨hy, h⟩
    have c1 := (card_le_card hs).trans (card_union_le _ _)
    have e1 : #(univ.filter (H.Adj v)) = H.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp
    have e2 : #(univ.filter (H0.Adj v)) = H0.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext; simp
    rw [e1, e2] at c1
    have c2 : (H.degree v : ℝ) ≤ H0.degree v + #(univ.filter fun y => H.Adj v y ∧ ¬ H0.Adj v y) := by
      exact_mod_cast c1
    linarith
  have hbip0' : bip = true → ∀ u v, H0.Adj u v → side u ≠ side v :=
    fun hb u v h => hbip hb u v (hsub u v h)
  have hExp0 : ExpCut H0 bip side κ := by
    rcases hK.hexp with ⟨hb1, hb2⟩ | ha
    · exact expCut_D H H0 bip side hbip hsub (Δ : ℝ) τ s κ ((1 - δ) * Δ - δ0) (3 * Δ * gd + rt)
        hK.hκ0.le hW hcut hmin0 hdtot hb1 (by rw [hδ0def]; linarith)
    · exact expCut_D2 H0 bip side hbip0' (Δ : ℝ) s κ ((1 - δ) * Δ - δ0) hK.hκ0.le hW hmin0
        (by rw [hδ0def]; linarith)
  -- palettes after removal
  have hmemP0 : ∀ v c, c ∈ P0 v ↔ c ∈ P v ∧ ¬ Dc v c ∧ ¬ Rc v c := by
    intro v c; simp only [hP0def, mem_filter]
  have hDcard : ∀ v, ((univ.filter fun c => Dc v c).card : ℝ) ≤ gd / 2 := fun v => (hDh v).2
  have hRcard : ∀ v, ((univ.filter fun c => Rc v c).card : ℝ) ≤ rv / 2 := fun v => (hRh v).2
  have hP0card : ∀ v, ((P v).card : ℝ) ≤ (P0 v).card + δ0 := by
    intro v
    have hs : P v ⊆ (P0 v ∪ univ.filter (fun c => Dc v c)) ∪ univ.filter (fun c => Rc v c) := by
      intro c hc
      simp only [mem_union, mem_filter, mem_univ, true_and, hmemP0]
      by_cases h1 : Dc v c
      · exact Or.inl (Or.inr h1)
      · by_cases h2 : Rc v c
        · exact Or.inr h2
        · exact Or.inl (Or.inl ⟨hc, h1, h2⟩)
    have c1 := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_union_le _ _) le_rfl))
    have c2 : ((P v).card : ℝ) ≤ (P0 v).card + (univ.filter fun c => Dc v c).card +
        (univ.filter fun c => Rc v c).card := by exact_mod_cast c1
    have := hDcard v
    have := hRcard v
    rw [hδ0def]; linarith
  set δ1 : ℝ := δ + (gd + rv) / 2 / Δ with hδ1def
  have hΔ0 : ∀ v, (Δ : ℝ) ≤ (P0 v).card + δ1 * Δ := by
    intro v
    have h1 := (hprop v).2
    have h2 := hP0card v
    have e : δ1 * Δ = δ * Δ + δ0 := by rw [hδ1def, hδ0def]; field_simp
    linarith
  set r : ℝ := γ * Δ + gd + rc with hrdef
  have hmissgen : ∀ (q : V → Prop) (c : Fin Δ), (({v | q v ∧ c ∉ P v}.ncard : ℕ) : ℝ) ≤ γ * Δ →
      (({v | q v ∧ c ∉ P0 v}.ncard : ℕ) : ℝ) ≤ r := by
    intro q c hq
    have hs : {v | q v ∧ c ∉ P0 v} ⊆ ({v | q v ∧ c ∉ P v} ∪ {v | Dc v c}) ∪ {v | Rc v c} := by
      intro v hv
      simp only [Set.mem_setOf_eq, Set.mem_union] at hv ⊢
      obtain ⟨h1, h2⟩ := hv
      rw [hmemP0] at h2
      by_cases hd : Dc v c
      · exact Or.inl (Or.inr hd)
      · by_cases hr : Rc v c
        · exact Or.inr hr
        · exact Or.inl (Or.inl ⟨h1, fun hc => h2 ⟨hc, hd, hr⟩⟩)
    have c1 := (Set.ncard_le_ncard hs (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (add_le_add (Set.ncard_union_le _ _) le_rfl))
    have c2 : (({v | q v ∧ c ∉ P0 v}.ncard : ℕ) : ℝ) ≤ ({v | q v ∧ c ∉ P v}.ncard : ℕ) +
        ({v | Dc v c}.ncard : ℕ) + ({v | Rc v c}.ncard : ℕ) := by exact_mod_cast c1
    have d1 := hDg.2 c
    have d2 := hRdC c
    rw [hrdef]
    linarith only [c2, hq, d1, d2]
  have hmiss0 : ∀ c, (({v | (bip → side v) ∧ c ∉ P0 v}.ncard : ℕ) : ℝ) ≤ r ∧
      (({v | (bip → side v = false) ∧ c ∉ P0 v}.ncard : ℕ) : ℝ) ≤ r :=
    fun c => ⟨hmissgen _ c (hmiss c).1, hmissgen _ c (hmiss c).2⟩
  -- balance of the leftover graph
  have hBalD : Bal bip side De Dc := dec_bal H hDec hDe hbip
  have hBal0 : Bal bip side H0.Adj (fun v c => c ∈ P0 v) := by
    have e1 : H.Adj = fun u v => De u v ∨ (fun u v => Re u v ∨ H0.Adj u v) u v := by
      funext u v; apply propext
      constructor
      · intro h
        by_cases hd : De u v
        · exact Or.inl hd
        by_cases hr : Re u v
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr ((hH0 u v).mpr ⟨h, hd, hr⟩))
      · rintro (h | h | h)
        · exact (hDe u v h).2
        · exact (hRe u v h).2.1
        · exact hsub u v h
    have e2 : (fun v c => c ∈ P v) = fun v c => Dc v c ∨ (fun v c => Rc v c ∨ c ∈ P0 v) v c := by
      funext v c; apply propext
      constructor
      · intro h
        by_cases hd : Dc v c
        · exact Or.inl hd
        by_cases hr : Rc v c
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr ((hmemP0 v c).mpr ⟨h, hd, hr⟩))
      · rintro (h | h | h)
        · exact hDc _ _ h
        · exact (hRc _ _ h).1
        · exact ((hmemP0 v c).mp h).1
    have hB := hBal
    rw [e1, e2] at hB
    have hB1 := bal_sub hB hBalD
      (fun u v hh => by
        rcases hh.2 with h | h
        · exact (hRe u v h).2.2 hh.1
        · exact ((hH0 u v).mp h).2.1 hh.1)
      (fun v c hh => by
        rcases hh.2 with h | h
        · exact (hRc v c h).2 hh.1
        · exact ((hmemP0 v c).mp h).2.1 hh.1)
    exact bal_sub hB1 hBalR
      (fun u v hh => ((hH0 u v).mp hh.2).2.2 hh.1)
      (fun v c hh => ((hmemP0 v c).mp hh.2).2.2 hh.1)
  have hbip0 : bip = true → ∀ u v, H0.Adj u v → side u ≠ side v :=
    fun hb u v h => hbip hb u v (hsub u v h)
  -- E2: the supported transport
  obtain ⟨w, hw1, hw2, hw3⟩ := hT δ1 κ r hK.hδ0 hK.hδ1 hK.hκ0 hK.h3r hK.hmv hK.hup V H0 Δ P0 bip side
    hbip0 hExp0 hBal0 hΔ0 hmiss0
  -- G: the packing
  have hcardN : Fintype.card V + Δ ≤ 4 * Δ := by
    have : (Fintype.card V : ℝ) + Δ ≤ 4 * Δ := by linarith
    exact_mod_cast this
  obtain ⟨𝒮, hS, hSd, hlef, hlefc, hwin⟩ := t9wAtGR Δ hK.Δ80 H0.Adj (fun v c => c ∈ P0 v)
    (fun u v h => ⟨h.symm, h.ne⟩) w hw1 hw2 hw3 hcardN
    (fun a z => univ.filter fun b => PD De0 Dc0 s(b, z) ∧ T10.Alw H P a b z)
    (gW Δ) hK.g00 hWR
  let Je : V → V → Prop := fun u v => H0.Adj u v ∧ ¬ TE 𝒮 u v
  let Jc : V → Fin Δ → Prop := fun v c => c ∈ P0 v ∧ ¬ TC 𝒮 v c
  have hmemJ : ∀ s ∈ 𝒮, ∃ a b c, H0.Adj a b ∧ c ∈ P0 a ∧ c ∈ P0 b ∧ s = {Sum.inl a, Sum.inl b, Sum.inr c} := hS
  have hTE : ∀ u v, TE 𝒮 u v → H0.Adj u v :=
    fun u v h => te_shape (R := H0.Adj) (fun a b hab => hab.symm)
      (fun s hs => by obtain ⟨a, b, c, h1, -, -, h4⟩ := hmemJ s hs; exact ⟨a, b, c, h1, h4⟩) h
  have hTC : ∀ v c, TC 𝒮 v c → c ∈ P0 v :=
    fun v c h => tc_shape (C := fun v c => c ∈ P0 v)
      (fun s hs => by obtain ⟨a, b, c, -, h2, h3, h4⟩ := hmemJ s hs; exact ⟨a, b, c, h2, h3, h4⟩) h
  have hcov1' : ∀ u v, Je u v → θ Δ ≤ ({c | Dc0 u c ∧ Dc0 v c}.ncard : ℕ) :=
    fun u v h => hcov1 u v (hsub u v h.1)
  have hcov2' : ∀ v c, Jc v c → θ Δ ≤ ({u | De0 v u ∧ Dc0 u c}.ncard : ℕ) :=
    fun v c h => hcov2 v c ((hmemP0 v c).mp h.1).1
  have hJe : ∀ u v, Je u v → Je v u ∧ H.Adj u v :=
    fun u v h => ⟨⟨h.1.symm, fun h' => h.2 (te_symm h')⟩, hsub u v h.1⟩
  have hJc : ∀ v c, Jc v c → c ∈ P v := fun v c h => ((hmemP0 v c).mp h.1).1
  have hJDe0 : ∀ u v, ¬ (Je u v ∧ De0 u v) :=
    fun u v h => ((hH0 u v).mp h.1.1).2.1 (hDe0 u v h.2).2
  have hJDc0 : ∀ v c, ¬ (Jc v c ∧ Dc0 v c) :=
    fun v c h => ((hmemP0 v c).mp h.1.1).2.1 (hDc0 v c h.2)
  have hDe0H : ∀ u v, De0 u v → De0 v u ∧ H.Adj u v :=
    fun u v h => ⟨(hDe0 u v h).1, (hDe u v (hDe0 u v h).2).2⟩
  have hDc0P : ∀ v c, Dc0 v c → c ∈ P v := fun v c h => hDc v c (hDc0 v c h)
  -- the window bound with `16 Δ²` windows
  have hκw : (Fintype.card ((V ⊕ Fin Δ) × (V ⊕ Fin Δ)) : ℝ) ≤ 16 * (Δ : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have : ((Fintype.card V + Δ : ℕ) : ℝ) ≤ 4 * Δ := by exact_mod_cast hcardN
    push_cast at this ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V + Δ)]
  have hwin' : ∀ a z : V ⊕ Fin Δ, ((winSR H P De0 Dc0 (Jset Je Jc) a z).card : ℝ) ≤
      T9G.WbG (Δ : ℝ) (gW Δ) (16 * (Δ : ℝ) ^ 2) :=
    fun a z => (winS_leR H P H0.Adj (fun v c => c ∈ P0 v) (fun u v h => ⟨h.symm, h.ne⟩) De0 Dc0 𝒮 a z).trans
      ((hwin a z).trans (WbG_mono_n _ _ (Nat.cast_nonneg _) hκw))
  -- T12: the window cover over the sample
  obtain ⟨𝒦, hK𝒦, hKd, hKJe, hKJc, hKE, hKC⟩ := cover_trans_winR H P De0 Dc0 Je Jc hDe0H hDc0P hJe hJc
    hJDe0 hJDc0 (θ Δ) (T9G.WbG (Δ : ℝ) (gW Δ) (16 * (Δ : ℝ) ^ 2)) hK.hθ hwin' hcov1' hcov2' hK.hcov
  have hSt : ∀ s ∈ 𝒮, IsTri H P s := by
    intro s hs
    obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hmemJ s hs
    exact ⟨a, b, c, hsub a b h1, ((hmemP0 a c).mp h2).1, ((hmemP0 b c).mp h3).1, h4⟩
  obtain ⟨f, hf1, hf2, hf3⟩ := glue H P bip side hbip hΔpos hBal De Dc Re Rc hDe hDc hRe hRc hBalR habs
    𝒮 𝒦 hSt hSd hK𝒦 hKd
    (fun u v h => ((hH0 u v).mp (hTE u v h)).elim (fun h1 h2 => ⟨h1, h2.1, h2.2⟩))
    (fun v c h => ((hmemP0 v c).mp (hTC v c h)).elim (fun h1 h2 => ⟨h1, h2.1, h2.2⟩))
    (fun u v h1 h2 h3 h4 => hKJe u v ⟨(hH0 u v).mpr ⟨h1, h2, h3⟩, h4⟩)
    (fun v c h1 h2 h3 h4 => hKJc v c ⟨(hmemP0 v c).mpr ⟨h1, h2, h3⟩, h4⟩)
    (fun u v h => (hKE u v h).elim
      (fun hj => Or.inl ⟨((hH0 u v).mp hj.1).1, ((hH0 u v).mp hj.1).2.1, ((hH0 u v).mp hj.1).2.2, hj.2⟩)
      (fun h0 => Or.inr (hDe0 u v h0).2))
    (fun v c h => (hKC v c h).elim
      (fun hj => Or.inl ⟨((hmemP0 v c).mp hj.1).1, ((hmemP0 v c).mp hj.1).2.1, ((hmemP0 v c).mp hj.1).2.2, hj.2⟩)
      (fun h0 => Or.inr (hDc0 v c h0)))
  exact ⟨f, hf1, hf2, hf3⟩

/-- **The numerics of the packing reserve at one `Δ`, dense cells** (arc count with `|V| ≤ 2Δ + 2`): a packing probability `p` and deviation `ε` with
`prelim_H`'s size conditions, giving the reserve degree `gD ≥ 4pΔ`, the window bound
`gW ≥ 1.005pΔ`, the coverage `θ ≤ (1-2δ-γ)Δp²(1-34p) - εp²Δ` and the arc count
`nA ≥ (4/3)(4.5pΔ² + pΔ²/100)`. -/
def ResNumHD (Δ : ℕ) (δ γ gD θ gW nA : ℝ) : Prop :=
  ∃ p ε : ℝ, 0 < p ∧ p ≤ 1 / 1000 ∧ 0 < ε ∧ ε ≤ 1 ∧ (64 : ℝ) ≤ Δ ∧ 0 ≤ γ ∧
    10 ^ 6 * Real.log (32 * (Δ : ℝ) ^ 2) ≤ p * Δ ∧
    17 / 2 * Real.log (32 * (Δ : ℝ) ^ 2) ≤ ε ^ 2 * p ^ 2 * Δ ∧
    4 * p * Δ ≤ gD ∧ 201 / 200 * p * Δ ≤ gW ∧
    θ ≤ (1 - 2 * δ - γ) * Δ * p ^ 2 * (1 - 34 * p) - ε * p ^ 2 * Δ ∧
    4 / 3 * (p * (3 / 2 * (2 * Δ + 2) * Δ) + p * (Δ : ℝ) ^ 2 / 100) ≤ nA

set_option maxHeartbeats 4000000 in
/-- **the packing reserve for dense cells** (`ResEnWD`) from E2 on the cell and `prelim_H` (`ResH.resH_Gp`). -/
theorem resEnWD_of (N : ℕ) (δ τ γ s : ℝ) (gD θ gW nA : ℕ → ℝ) (hT : H4supp)
    (hnum : ∀ Δ : ℕ, 2 ^ N ≤ Δ → ResNumHD Δ δ γ (gD Δ) (θ Δ) (gW Δ) (nA Δ)) :
    ResEnWD N δ τ γ s gD gD θ gW nA := by
  intro V _ _ H _ Δ P bip side hN hV3 hV2 hbip hcut hW hBal hprop hmiss κ hκ hexp hδ hδ4 h3 hmv hup
  obtain ⟨p, ε, hp, hp1, hε, hε1, hΔ64, hγ, hpD, hε2, hgD, hgW, hθ, hnA⟩ := hnum Δ hN
  have hΔpos : 0 < Δ := by
    have : (0 : ℝ) < Δ := by linarith
    exact_mod_cast this
  have hΔR : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hPd : ∀ v, (P v).card = H.degree v := fun v => (hprop v).1
  have hmin : ∀ v, (1 - δ) * Δ ≤ H.degree v := by
    intro v
    have h1 := (hprop v).2
    have e : ((P v).card : ℝ) = H.degree v := by exact_mod_cast (hprop v).1
    linarith
  -- the first transport: E2 on the cell
  have hExp : ExpCut H bip side κ := by
    rcases hexp with ⟨hb1, hb2⟩ | ha
    · refine expCut_D H H bip side hbip (fun u v h => h) (Δ : ℝ) τ s κ ((1 - δ) * Δ) 0 hκ.le hW hcut
        hmin ?_ (by linarith) hb2
      have : (univ.filter fun p : V × V => H.Adj p.1 p.2 ∧ ¬ H.Adj p.1 p.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro q _ hq; exact hq.2 hq.1
      rw [this]; simp
    · exact expCut_D2 H bip side hbip (Δ : ℝ) s κ ((1 - δ) * Δ) hκ.le hW hmin ha
  obtain ⟨w, hw1, hw2, hw3⟩ := hT δ κ (γ * Δ) hδ hδ4 hκ h3 hmv hup V H Δ P bip side hbip hExp hBal
    (fun v => (hprop v).2) hmiss
  -- the neighbourhood colour misses
  have hcolT : ∀ c : Fin Δ, ((univ.filter fun v => (bip = true → side v = true) ∧ c ∉ P v).card : ℝ)
      ≤ γ * Δ := by
    intro c; have := (hmiss c).1; rw [T2.ncard_filter] at this; exact this
  have hcolF : ∀ c : Fin Δ, ((univ.filter fun v => (bip = true → side v = false) ∧ c ∉ P v).card : ℝ)
      ≤ γ * Δ := by
    intro c; have := (hmiss c).2; rw [T2.ncard_filter] at this; exact this
  have hcol := T10B.hcol_of_sides H P bip side (γ * Δ) hbip hcolT hcolF
  obtain ⟨𝒬, hTri, hdisj, hDg, hwin, hc1, hc2, harc⟩ := ResH.resH_Gp H P δ γ hδ hγ hΔ64 hV3
    (fun v => by convert hPd v) (fun v => (hprop v).2) hcol w (fun u v c => (hw1 u v c)) hw2 hw3
    p ε hp hp1 hε hε1 hpD hε2
  have hshapeE : ∀ s ∈ 𝒬, ∃ a b c, H.Adj a b ∧ s = {Sum.inl a, Sum.inl b, Sum.inr c} := by
    intro s hs; obtain ⟨a, b, c, h1, -, -, h4⟩ := hTri s hs; exact ⟨a, b, c, h1, h4⟩
  have hshapeC : ∀ s ∈ 𝒬, ∃ a b c, c ∈ P a ∧ c ∈ P b ∧ s = {Sum.inl a, Sum.inl b, Sum.inr c} := by
    intro s hs; obtain ⟨a, b, c, -, h2, h3, h4⟩ := hTri s hs; exact ⟨a, b, c, h2, h3, h4⟩
  have hDgg : Dg (TE 𝒬) (TC 𝒬) (gD Δ) :=
    ⟨fun v => (hDg.1 v).trans hgD, fun c => (hDg.2 c).trans hgD⟩
  refine ⟨TE 𝒬, TC 𝒬, TE 𝒬, TC 𝒬, fun u v h => ⟨te_symm h, te_shape (R := H.Adj)
    (fun a b hab => hab.symm) hshapeE h⟩, fun v c h => tc_shape (C := fun v c => c ∈ P v) hshapeC h,
    dec_of_tri H P hΔpos hTri hdisj, hDgg, fun u v h => ⟨te_symm h, h⟩, fun v c h => h, hDgg,
    fun u v huv => (hθ.trans (hc1 u v huv)), fun v c hc => (hθ.trans (hc2 v c hc)), ?_,
    fun a z => (hwin a z).trans hgW⟩
  have hV : 3 / 2 * (Fintype.card V : ℝ) * Δ ≤ 3 / 2 * (2 * Δ + 2) * Δ := by nlinarith
  have : p * (3 / 2 * Fintype.card V * Δ) ≤ p * (3 / 2 * (2 * Δ + 2) * Δ) :=
    mul_le_mul_of_nonneg_left hV hp.le
  linarith

end MainEWD
end Pal
end OverfullExplicit.Palette.Bridges
