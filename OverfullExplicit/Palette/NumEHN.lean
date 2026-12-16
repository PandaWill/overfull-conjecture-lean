import OverfullExplicit.Palette.NumEHNib

/-!
# The packing reserve with the nibble T12

* `Cut.NumEN`: `NumE` with T12's window condition `16 WbG ≤ θ` (and `0 < θ`) replaced by the nibble's
  `NibCov Δ θ (WbG Δ g0 (16Δ²))`;
* `Pal.main_EnWN`: `main_EnW` with `cover_trans_winR_nib` in place of `cover_trans_winR`;
* `resNumHN`: `ResNumH` at `pH K` with `ε = 1/100`, `21 ≤ K ≤ 640` (coverage `θHe K (1/100)`);
* `numE_of_fracHN`, `palE_of_absEBnHN`: the branch palette from the glue's `AbsEBn … gDH nAH …` and
  `NibCov` (`nibcov_21/28/32`).
-/

namespace OverfullExplicit.Palette.Cut

/-- `NumE` with the nibble T12 condition `NibCov` in place of `0 < θ`, `16 WbG ≤ θ` -/
structure NumEN (Δ : ℕ) (δ τ γ s gD g0 θ rV rC rT κ : ℝ) : Prop where
  Δ80 : 2 ^ 80 ≤ Δ
  gD0 : 0 ≤ gD
  g00 : 0 ≤ g0
  rV0 : 0 ≤ rV
  hκ0 : 0 < κ
  hexp : (κ * (s * Δ / 2) + (3 * Δ * gD + rT) ≤ τ * (Δ : ℝ) ^ 2 ∧
      κ + Δ / 4 ≤ (1 - δ) * Δ - (gD + rV) / 2) ∨ κ + s * Δ / 4 ≤ (1 - δ) * Δ - (gD + rV) / 2
  hδ0 : 0 ≤ δ + (gD + rV) / 2 / Δ
  hδ1 : δ + (gD + rV) / 2 / Δ ≤ 4 / 25
  h3r : 3 * (γ * Δ + gD + rC) < κ
  hmv : 2 * (γ * Δ + gD + rC) ≤ (1 - 2 * (δ + (gD + rV) / 2 / Δ)) * (κ - 3 * (γ * Δ + gD + rC))
  hup : κ - (γ * Δ + gD + rC) ≤ 2 * (1 - 2 * (δ + (gD + rV) / 2 / Δ)) * (κ - 3 * (γ * Δ + gD + rC))
  hnib : Bridges.Pal.NibCov Δ θ (T9G.WbG (Δ : ℝ) g0 (16 * (Δ : ℝ) ^ 2))

end OverfullExplicit.Palette.Cut

namespace OverfullExplicit.Palette.Bridges

open Finset

namespace Pal
section MainEWN
open Cut
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}

set_option maxHeartbeats 0 in
/-- **The palette theorem with the packing reserve and the nibble T12** (`Δ` units; `NumEN`): from the absorber `AbsEBn`, the
reserve `ResEnW` (restricted windows `≤ gW`), E2 (`H4supp`), G's packing over the restricted windows and
T12 over them, under `NumE` with `gW` in the window slot. -/
theorem main_EnWN (N : ℕ) (δ τ γ s : ℝ) (gD g0 θ gW nA rV rC rT : ℕ → ℝ)
    (hA : AbsEBn N δ τ γ s gD nA rV rC rT) (hR : ResEnW N δ τ γ s gD g0 θ gW nA) (hT : H4supp)
    (hδ : 0 ≤ δ) (hrC : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ rC Δ) (hrT : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ rT Δ)
    (hnum : ∀ Δ : ℕ, 2 ^ N ≤ Δ → ∃ κ, NumEN Δ δ τ γ s (gD Δ) (gW Δ) (θ Δ) (rV Δ) (rC Δ) (rT Δ) κ) :
    PalE N δ τ γ s := by
  intro V _ _ H _ Δ P bip side hN hV3 hbip hcut hW hprop hcol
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
    hR V H Δ P bip side hN hV3 hbip hcut hW hBal hprop hmiss κ hK.hκ0 hexpR hδ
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
  obtain ⟨𝒦, hK𝒦, hKd, hKJe, hKJc, hKE, hKC⟩ := cover_trans_winR_nib H P De0 Dc0 Je Jc hDe0H hDc0P hJe hJc
    hJDe0 hJDc0 (θ Δ) (T9G.WbG (Δ : ℝ) (gW Δ) (16 * (Δ : ℝ) ^ 2)) hwin' hcov1' hcov2' hcardN hK.hnib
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

end MainEWN

section NumEHN
open Cut

set_option maxHeartbeats 4000000 in
theorem resNumHN {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) {K δ γ : ℝ} (hK : 21 ≤ K) (hK640 : K ≤ 640)
    (hγ : 0 ≤ γ) : ResNumH Δ δ γ (gDH K Δ) (θHe K (1 / 100) δ γ Δ) (gWH K Δ) (nAH K Δ) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hΔbig : (2 : ℝ) ^ 96 ≤ Δ := by exact_mod_cast hΔ
  have hx := log_ge hΔ
  set x := Real.log (Δ : ℝ) with hxdef
  have hx66 : (66 : ℝ) ≤ x := by push_cast at hx; linarith
  have hx0 : 0 ≤ x := by linarith
  have hpE := pE_pos hΔ
  have hp0 : 0 < pH K Δ := by unfold pH; positivity
  have hp1 := pH_le hΔ (by linarith) hK640
  have hsq := pH_sq_mul (K := K) hx0 hΔ0
  rw [← hxdef] at hsq
  have hL : Real.log (32 * (Δ : ℝ) ^ 2) ≤ 3 * x := by
    have h1 : 32 * (Δ : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 3 := by
      have : (32 : ℝ) ≤ Δ := le_trans (by norm_num) hΔbig
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  refine ⟨pH K Δ, 1 / 100, hp0, hp1.trans (by norm_num), by norm_num, by norm_num,
    le_trans (by norm_num) hΔbig, hγ, ?_, ?_, le_rfl, le_rfl, by unfold θHe; exact le_rfl, le_rfl⟩
  · -- `pΔ = K x (sΔ)`, `sΔ ≥ 3·10⁴`
    have hs : (1000000 : ℝ) ≤ Real.sqrt (x / Δ) * Δ := by
      have h1 : (Real.sqrt (x / Δ) * Δ) ^ 2 = x * Δ := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hx0 hΔr.le)]; field_simp
      have h2 : (1000000 : ℝ) ^ 2 ≤ (Real.sqrt (x / Δ) * Δ) ^ 2 := by
        rw [h1]
        have : (1000000 : ℝ) ^ 2 ≤ 2 ^ 96 := by norm_num
        nlinarith
      exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp h2
    have e : pH K Δ * Δ = K * x * (Real.sqrt (x / Δ) * Δ) := by
      unfold pH pE; rw [← hxdef]; ring
    rw [e]
    have : 21 * x * 1000000 ≤ K * x * (Real.sqrt (x / Δ) * Δ) := by
      have a1 : 21 * x ≤ K * x := mul_le_mul_of_nonneg_right hK hx0
      exact mul_le_mul a1 hs (by norm_num) (by positivity)
    nlinarith
  · -- `ε² p² Δ = K² x³ / 10⁶`
    have e : (1 / 100 : ℝ) ^ 2 * pH K Δ ^ 2 * Δ = K ^ 2 * x ^ 3 / 10 ^ 4 := by
      have : (1 / 100 : ℝ) ^ 2 * pH K Δ ^ 2 * Δ = (pH K Δ ^ 2 * Δ) / 10 ^ 4 := by ring
      rw [this, hsq]
    rw [e]
    have hK2 : (441 : ℝ) ≤ K ^ 2 := by nlinarith
    have hx2 : (4356 : ℝ) ≤ x ^ 2 := by nlinarith
    have h3 : 441 * 4356 * x ≤ K ^ 2 * x ^ 3 := by
      have : (441 : ℝ) * 4356 ≤ K ^ 2 * x ^ 2 := mul_le_mul hK2 hx2 (by norm_num) (by positivity)
      have := mul_le_mul_of_nonneg_right this hx0
      nlinarith
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

set_option maxHeartbeats 4000000 in
/-- **`NumEN` (nibble T12) for the packing reserve from the absorber budgets in `Δ` units** (`numE_of_frac` with the packing reserve's
reserve degree `gDH ≤ gΔ`, window bound `gWH` and coverage `θH`). -/
theorem numE_of_fracHN {Δ : ℕ} (hΔ : 2 ^ 96 ≤ Δ) {K κm δ τ γ s g ρV ρC ρT k rV rC rT : ℝ}
    (hK0 : 0 < K) (hK640 : K ≤ 640) (hκm0 : 0 ≤ κm) (hκm1 : κm ≤ 1)
    (hnib : NibCov Δ (θHe K (1 / 100) δ γ Δ) (T9G.WbG (Δ : ℝ) (gWH K Δ) (16 * (Δ : ℝ) ^ 2)))
    (hg : gDH K Δ ≤ g * Δ) (hrV0 : 0 ≤ rV) (hrV : rV ≤ ρV * Δ) (hrC0 : 0 ≤ rC) (hrC : rC ≤ ρC * Δ)
    (hrT : rT ≤ ρT * (Δ : ℝ) ^ 2)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hK : κm ≤ 1 - 2 * δ - γ) (hk : 0 < k)
    (hexp : (k * (s / 2) + (3 * g + ρT) ≤ τ ∧ k + 1 / 4 ≤ (1 - δ) - (g + ρV) / 2) ∨
      k + s / 4 ≤ (1 - δ) - (g + ρV) / 2)
    (hs : 0 ≤ s)
    (hD1 : δ + (g + ρV) / 2 ≤ 4 / 25)
    (h3 : 3 * (γ + g + ρC) < k)
    (hmv : 2 * (γ + g + ρC) ≤ (1 - 2 * (δ + (g + ρV) / 2)) * (k - 3 * (γ + g + ρC)))
    (hup : k - (γ + g + ρC) ≤ 2 * (1 - 2 * (δ + (g + ρV) / 2)) * (k - 3 * (γ + g + ρC))) :
    NumEN Δ δ τ γ s (gDH K Δ) (gWH K Δ) (θHe K (1 / 100) δ γ Δ) rV rC rT (k * Δ) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hpE := pE_pos hΔ
  have hp0 : 0 < pH K Δ := by unfold pH; positivity
  have hgD0 : 0 ≤ gDH K Δ := by unfold gDH; positivity
  set gd := gDH K Δ with hgd
  set Dr : ℝ := (Δ : ℝ) with hDr
  set R : ℝ := γ + g + ρC with hR
  set D1 : ℝ := δ + (g + ρV) / 2 with hD1def
  set r : ℝ := γ * Dr + gd + rC with hr
  set δ1 : ℝ := δ + (gd + rV) / 2 / Dr with hδ1
  have hr_le : r ≤ R * Dr := by rw [hr, hR]; nlinarith
  have hδ1_le : δ1 ≤ D1 := by
    rw [hδ1, hD1def]
    have : (gd + rV) / 2 / Dr ≤ (g + ρV) / 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hδ1_0 : 0 ≤ δ1 := by rw [hδ1]; positivity
  have ht : 0 < 1 - 2 * D1 := by linarith
  have hΔ80 : 2 ^ 80 ≤ Δ := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hΔ
  refine ⟨hΔ80, hgD0, by unfold gWH; positivity, hrV0, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, hnib⟩
  · rcases hexp with ⟨h1, h2⟩ | h1
    · left
      refine ⟨?_, ?_⟩
      · have e1 : k * Dr * (s * Dr / 2) = k * (s / 2) * Dr ^ 2 := by ring
        have e2 : 3 * Dr * gd ≤ 3 * Dr * (g * Dr) := mul_le_mul_of_nonneg_left hg (by positivity)
        have e3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Dr)
        have e4 : 3 * Dr * (g * Dr) = 3 * g * Dr ^ 2 := by ring
        linarith
      · have e := mul_le_mul_of_nonneg_right h2 hΔr.le
        linarith
    · right
      have e := mul_le_mul_of_nonneg_right h1 hΔr.le
      linarith
  · exact hδ1_0
  · linarith
  · have e := mul_lt_mul_of_pos_right h3 hΔr
    have e2 : 3 * R * Dr = 3 * (R * Dr) := by ring
    linarith
  · have hkR : 0 ≤ k - 3 * R := by
      have : 0 ≤ R := by
        have : 0 ≤ g * Dr := le_trans hgD0 hg
        have hg0 : 0 ≤ g := by
          by_contra h; push Not at h; nlinarith
        have : 0 ≤ ρC * Dr := le_trans hrC0 hrC
        have hρC : 0 ≤ ρC := by
          by_contra h; push Not at h; nlinarith
        rw [hR]; linarith
      linarith
    have e' := mul_le_mul_of_nonneg_right hkR hΔr.le
    have hk3 : 0 ≤ k * Dr - 3 * r := by
      have e2 : (k - 3 * R) * Dr = k * Dr - 3 * (R * Dr) := by ring
      linarith
    have hA'A : k * Dr - 3 * (R * Dr) ≤ k * Dr - 3 * r := by linarith
    have p1 := mul_le_mul_of_nonneg_left hA'A ht.le
    have ht1 : 1 - 2 * D1 ≤ 1 - 2 * δ1 := by linarith
    have p2 := mul_le_mul_of_nonneg_right ht1 hk3
    have a1 : (1 - 2 * D1) * (k * Dr - 3 * (R * Dr)) ≤ (1 - 2 * δ1) * (k * Dr - 3 * r) := by
      linarith
    have a2 : 2 * (R * Dr) ≤ (1 - 2 * D1) * (k * Dr - 3 * (R * Dr)) := by
      have := mul_le_mul_of_nonneg_right hmv hΔr.le
      have e : (1 - 2 * D1) * (k * Dr - 3 * (R * Dr)) = (1 - 2 * D1) * (k - 3 * R) * Dr := by ring
      linarith
    linarith
  · have hkR : 3 * R ≤ k := by linarith
    have hup' : R * (6 * (1 - 2 * D1) - 1) ≤ k * (2 * (1 - 2 * D1) - 1) := by linarith
    have ht1 : 1 - 2 * D1 ≤ 1 - 2 * δ1 := by linarith
    have h16 : 1 / 6 < 1 - 2 * D1 := by linarith
    have b1 : r * (6 * (1 - 2 * δ1) - 1) ≤ R * Dr * (6 * (1 - 2 * δ1) - 1) :=
      mul_le_mul_of_nonneg_right hr_le (by linarith)
    have b2 : 0 ≤ (2 * k - 6 * R) * Dr * ((1 - 2 * δ1) - (1 - 2 * D1)) :=
      mul_nonneg (mul_nonneg (by linarith) hΔr.le) (by linarith)
    have b3 := mul_le_mul_of_nonneg_right hup' hΔr.le
    have goal : r * (6 * (1 - 2 * δ1) - 1) ≤ k * Dr * (2 * (1 - 2 * δ1) - 1) := by
      linarith [b1, b2, b3]
    linarith [goal]

/-- **The branch palette from the arc-counted absorber with the packing reserve and the nibble T12**
(`AbsEBn … gDH K, nAH K …`). -/
theorem palE_of_absEBnHN {N : ℕ} (hN : 96 ≤ N) {K κm δ τ γ s g ρV ρC ρT k : ℝ} {rV rC rT : ℕ → ℝ}
    (hK : 21 ≤ K) (hK640 : K ≤ 640) (hκm0 : 0 ≤ κm) (hκm1 : κm ≤ 1)
    (hnib : ∀ Δ : ℕ, 2 ^ N ≤ Δ →
      NibCov Δ (θHe K (1 / 100) δ γ Δ) (T9G.WbG (Δ : ℝ) (gWH K Δ) (16 * (Δ : ℝ) ^ 2)))
    (hA : Cut.AbsEBn N δ τ γ s (gDH K) (nAH K) rV rC rT)
    (hg : ∀ Δ : ℕ, 2 ^ N ≤ Δ → gDH K Δ ≤ g * Δ)
    (hb : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ rV Δ ∧ rV Δ ≤ ρV * Δ ∧ 0 ≤ rC Δ ∧ rC Δ ≤ ρC * Δ ∧
      rT Δ ≤ ρT * (Δ : ℝ) ^ 2)
    (hrT : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 0 ≤ rT Δ)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hκ : κm ≤ 1 - 2 * δ - γ) (hk : 0 < k) (hs : 0 ≤ s)
    (hexp : (k * (s / 2) + (3 * g + ρT) ≤ τ ∧ k + 1 / 4 ≤ (1 - δ) - (g + ρV) / 2) ∨
      k + s / 4 ≤ (1 - δ) - (g + ρV) / 2)
    (hD1 : δ + (g + ρV) / 2 ≤ 4 / 25)
    (h3 : 3 * (γ + g + ρC) < k)
    (hmv : 2 * (γ + g + ρC) ≤ (1 - 2 * (δ + (g + ρV) / 2)) * (k - 3 * (γ + g + ρC)))
    (hup : k - (γ + g + ρC) ≤ 2 * (1 - 2 * (δ + (g + ρV) / 2)) * (k - 3 * (γ + g + ρC))) :
    Cut.PalE N δ τ γ s := by
  have h96 : ∀ Δ : ℕ, 2 ^ N ≤ Δ → 2 ^ 96 ≤ Δ :=
    fun Δ h => le_trans (Nat.pow_le_pow_right (by norm_num) hN) h
  refine main_EnWN N δ τ γ s (gDH K) (gDH K) (θHe K (1 / 100) δ γ) (gWH K) (nAH K) rV rC rT hA
    (resEnW_of N δ τ γ s (gDH K) (θHe K (1 / 100) δ γ) (gWH K) (nAH K) T11Supp.t11_supp
      (fun Δ hΔ => resNumHN (h96 Δ hΔ) hK hK640 hγ))
    T11Supp.t11_supp hδ (fun Δ hΔ => (hb Δ hΔ).2.2.1) hrT (fun Δ hΔ => ⟨k * Δ, ?_⟩)
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb Δ hΔ
  exact numE_of_fracHN (h96 Δ hΔ) (by linarith) hK640 hκm0 hκm1 (hnib Δ hΔ) (hg Δ hΔ) b1 b2 b3 b4 b5 hδ hγ hκ hk
    hexp hs hD1 h3 hmv hup

end NumEHN
end Pal
end OverfullExplicit.Palette.Bridges
