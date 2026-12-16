import OverfullExplicit.AssemblyE

/-!
# The dense root with the D5 threshold and the dense cell size

* **D5** (`largeBDAt_of_stepsA`, `largeBD_EcA`): `StepG1At N0` returns `H` with `Δ(H) = Δ(G)` and
  `|W| ≤ |V|`, so for `n ≤ 2Δ + 2` and `2A + 3 ≤ N0` we get `A < Δ`: the critical step is needed only
  at `N0' = 3A` (`A = max(2^N, Δ₁, 10240k⁴)`), not at `3·max(...)`-sized `N0`.
* **Dense cells** (`PalTolEsD`, `part_colouringEsD`, `glue_stepEsD`, `stepG23_EDcD`, `largeBD_EcAD`):
  the palette is asked only for cells with `|V| ≤ 2Δ + 2` (`card PS ≤ card W ≤ 2Δ + 2`), which is
  what the dense reserve size `|V| ≤ 2.005Δ` needs.
-/

namespace OverfullExplicit.AsmWrap.Assembly

open SimpleGraph
open OverfullExplicit.Leaves.B1.B1 (Cov)
open OverfullExplicit.Partition.EPart (OutE PartitionThmE lowSet θk x0k lowSet_card_le)

/-! ### D5: the dense root at `2A + 3 ≤ N0` -/

/-- **D5**: the dense `LargeBDAt N0` from the critical step at `3A` when `2A + 3 ≤ N0` -/
theorem largeBDAt_of_stepsA {N0 A : ℕ} (hN65 : 65536 ≤ N0) (h1 : StepG1At N0)
    (h23 : StepG23DAt (3 * A)) (hA : 2 * A + 3 ≤ N0) : LargeBDAt N0 := by
  intro V _ G _ hn hd hlt hfeas
  have hN0 : 0 < N0 := by omega
  have hΔ : 0 < G.maxDegree := by
    have : N0 ≤ Fintype.card V := hn
    omega
  by_contra hno
  have hnc : ¬ Colourable G G.maxDegree := fun hc => hno (lineGraph_of_colourable G hc)
  obtain ⟨W, _, _, H, _, hmax, hcard, hnoiso, hnc', hmin, hfe⟩ := h1 V G hn hlt hfeas hnc
  have hAΔ : A < G.maxDegree := by
    have : N0 ≤ Fintype.card V := hn
    omega
  exact h23 W H (by rw [hmax]; omega) (by rw [hmax]; omega) (by rw [hmax]; omega) hnoiso hnc' hmin hfe

/-! ### The dense palette interface with the cell size `≤ 2Δ + 2` -/

/-- `PalTolEs` for dense cells: the palette is asked only for cells on `≤ 2Δ + 2` vertices -/
def PalTolEsD (N : ℕ) (δ τ γ s : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ → (Fintype.card V : ℝ) ≤ 2 * Δ + 2 →
    (bip → ∀ u v, H.Adj u v → side u ≠ side v) →
    ShoreCutD H bip side Δ τ →
    ((OverfullExplicit.Palette.Cut.CovW bip side).card : ℝ) ≤ s * Δ →
    (∀ v, (P v).card = H.degree v ∧ (Δ : ℝ) ≤ (P v).card + δ * Δ) →
    (∀ c, if bip then {v | side v ∧ c ∈ P v}.ncard = {v | side v = false ∧ c ∈ P v}.ncard ∧
        ({v | side v ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ ∧
        ({v | side v = false ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ
      else Even {v | c ∈ P v}.ncard ∧ ({v | c ∉ P v}.ncard : ℝ) ≤ γ * Δ) →
    ∃ f : V → V → Fin Δ, (∀ u v, H.Adj u v → f u v = f v u) ∧
      (∀ u v w, H.Adj u v → H.Adj u w → f u v = f u w → v = w) ∧
      ∀ v c, c ∈ P v ↔ ∃ w, H.Adj v w ∧ f v w = c

/-- the palette theorem applied to each part, dense (`PalTolEsD`: the cell has `≤ 2Δ + 2` vertices) -/
theorem part_colouringEsD {N : ℕ} {δ τ γ s : ℝ} (hPal : PalTolEsD N δ τ γ s)
    {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (pk : PalOKE gp N δ τ γ) (hd : Fintype.card W ≤ 2 * H.maxDegree + 2)
    (hcovs : ∀ i, ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ s * H.maxDegree)
    (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (hg : PaletteReadyU gp g) (i : Fin 5) :
    ∃ f : PS gp i → PS gp i → Fin H.maxDegree, PCol ((Cg gp).induce (PS gp i)) f ∧
      ∀ (v : PS gp i) c, c ∈ Pal gp g v.1 ↔ ∃ w, ((Cg gp).induce (PS gp i)).Adj v w ∧ f v w = c := by
  classical
  by_cases hne : ∃ v0, gp.part v0 = some i
  swap
  · refine ⟨fun v => (hne ⟨v.1, v.2⟩).elim, ⟨fun v => (hne ⟨v.1, v.2⟩).elim, fun v => (hne ⟨v.1, v.2⟩).elim⟩,
      fun v => (hne ⟨v.1, v.2⟩).elim⟩
  have key := hPal (PS gp i) ((Cg gp).induce (PS gp i))
    H.maxDegree (fun v => Pal gp g v.1) (gp.bip i) (fun v => gp.side v.1)
  have hm3r : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast gp.hm3
  have hcardV : (Fintype.card (PS gp i) : ℝ) < 3 * H.maxDegree := by
    have : Fintype.card (PS gp i) ≤ Fintype.card W := Fintype.card_subtype_le _
    have : (Fintype.card (PS gp i) : ℝ) ≤ Fintype.card W := by exact_mod_cast this
    linarith
  have hvδ := pk.hvδ
  have hcardD : (Fintype.card (PS gp i) : ℝ) ≤ 2 * H.maxDegree + 2 := by
    have : Fintype.card (PS gp i) ≤ Fintype.card W := Fintype.card_subtype_le _
    have : Fintype.card (PS gp i) ≤ 2 * H.maxDegree + 2 := this.trans hd
    exact_mod_cast this
  obtain ⟨f, hf1, hf2, hf3⟩ := key pk.hbig hcardV hcardD
    (fun hb u v huv => ((Cg_adj_iff gp _ _).1 huv).2.2.2 i u.2 hb)
    (shoreCut_partE gp pk i)
    (by rw [covW_card_PS gp i]; exact hcovs i)
    (by
      intro v
      refine ⟨?_, ?_⟩
      · rw [card_Pal gp g hg.1 v.1, Ci_degree gp i v]
      · have := Cg_deg_ge gp v.1 (by rw [v.2]; simp)
        have e : (Pal gp g v.1).card = (Cg gp).degree v.1 := card_Pal gp g hg.1 v.1
        rw [e]
        linarith)
    (by
      intro c
      have hcov : (({v : PS gp i | c ∉ Pal gp g v.1} : Set (PS gp i)).ncard : ℝ) ≤
          γ * H.maxDegree := by
        have e := ncard_sub gp i (fun w => c ∉ Pal gp g w)
        have e2 : ({w : W | gp.part w = some i ∧ c ∉ Pal gp g w} : Set W).ncard ≤
            ({w : W | gp.part w ≠ none ∧ Cov (Jp gp) g c (Sum.inl w)} : Set W).ncard := by
          apply Set.ncard_le_ncard _ (Set.toFinite _)
          intro w hw
          have := hw.2
          rw [mem_Pal, not_not] at this
          exact ⟨by rw [hw.1]; simp, this⟩
        have h3 := hg.2.1 c
        have h4 : (({v : PS gp i | c ∉ Pal gp g v.1} : Set (PS gp i)).ncard : ℝ) ≤
            (({w : W | gp.part w ≠ none ∧ Cov (Jp gp) g c (Sum.inl w)} : Set W).ncard : ℝ) := by
          exact_mod_cast e.le.trans e2
        have := pk.hpal
        linarith
      show if gp.bip i = true then _ else _
      by_cases hb : gp.bip i = true
      · rw [if_pos hb]
        refine ⟨?_, ?_, ?_⟩
        · have e1 := ncard_sub gp i (fun w => gp.side w = true ∧ c ∈ Pal gp g w)
          have e2 := ncard_sub gp i (fun w => gp.side w = false ∧ c ∈ Pal gp g w)
          have := hg.2.2.2 c i hb
          simp only [mem_Pal] at e1 e2 ⊢
          rw [e1, e2]; exact this
        · refine le_trans ?_ hcov
          have hsub : {v : PS gp i | gp.side v.1 = true ∧ c ∉ Pal gp g v.1} ⊆
              {v : PS gp i | c ∉ Pal gp g v.1} := fun v hv => hv.2
          exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
        · refine le_trans ?_ hcov
          have hsub : {v : PS gp i | gp.side v.1 = false ∧ c ∉ Pal gp g v.1} ⊆
              {v : PS gp i | c ∉ Pal gp g v.1} := fun v hv => hv.2
          exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
      · rw [if_neg hb]
        have hb' : gp.bip i = false := by simpa using hb
        refine ⟨?_, hcov⟩
        have e := ncard_sub gp i (fun w => c ∈ Pal gp g w)
        have := hg.2.2.1 c i hb'
        simp only [mem_Pal] at e ⊢
        rw [e]; exact this)
  exact ⟨f, ⟨hf1, hf2⟩, hf3⟩

/-- B-II, dense (`PalTolEsD`): a `PaletteReadyU` colouring of `J'` extends to a `Δ`-colouring of `H` -/
theorem glue_stepEsD {N : ℕ} {δ τ γ s : ℝ} (hPal : PalTolEsD N δ τ γ s)
    {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (gp : GoodPart H) (pk : PalOKE gp N δ τ γ) (hd : Fintype.card W ≤ 2 * H.maxDegree + 2)
    (hcovs : ∀ i, ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ s * H.maxDegree)
    (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (hg : PaletteReadyU gp g) : Colourable H H.maxDegree := by
  classical
  have hΔ : 0 < H.maxDegree := gp.hΔ0
  choose fam hfam using part_colouringEsD hPal gp pk hd hcovs g hg
  let fC : W → W → Fin H.maxDegree := fun x y =>
    if h : ∃ i, gp.part x = some i ∧ gp.part y = some i then
      fam h.choose ⟨x, h.choose_spec.1⟩ ⟨y, h.choose_spec.2⟩ else ⟨0, hΔ⟩
  have fC_eq : ∀ i x y (hx : gp.part x = some i) (hy : gp.part y = some i),
      fC x y = fam i ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro i x y hx hy
    have h : ∃ i, gp.part x = some i ∧ gp.part y = some i := ⟨i, hx, hy⟩
    show (if h : ∃ i, gp.part x = some i ∧ gp.part y = some i then
      fam h.choose ⟨x, h.choose_spec.1⟩ ⟨y, h.choose_spec.2⟩ else ⟨0, hΔ⟩) = _
    rw [dif_pos h]
    apply fam_irrel
    have h1 : gp.part x = some h.choose := h.choose_spec.1
    exact (Option.some.inj (hx.symm.trans h1)).symm
  have hpart : ∀ x y, (Cg gp).Adj x y → ∃ i, gp.part x = some i ∧ gp.part y = some i := by
    intro x y hxy
    obtain ⟨-, h2, h3, -⟩ := hxy
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h3
    exact ⟨i, hi, by rw [← h2]; exact hi⟩
  have hfC : PCol (Cg gp) fC := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨i, hx, hy⟩ := hpart x y hxy
      rw [fC_eq i x y hx hy, fC_eq i y x hy hx]
      exact (hfam i).1.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · intro x y y' hxy hxy'
      obtain ⟨i, hx, hy⟩ := hpart x y hxy
      obtain ⟨i', hx', hy'⟩ := hpart x y' hxy'
      have : i' = i := by rw [hx] at hx'; exact (Option.some.inj hx').symm
      subst this
      intro e
      rw [fC_eq i' x y hx hy, fC_eq i' x y' hx hy'] at e
      have := (hfam i').1.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨y', hy'⟩ hxy hxy' e
      exact congrArg Subtype.val this
  have hP : ∀ v c, c ∈ Pal gp g v ↔ ∃ w, (Cg gp).Adj v w ∧ fC v w = c := by
    intro v c
    rcases hv : gp.part v with _ | i
    · constructor
      · intro hc
        exfalso
        have h1 := card_Pal gp g hg.1 v
        have h2 : (Cg gp).degree v = 0 := by
          rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_neighborFinset] at hw
          exact (hw.2.2.1) hv
        have : 0 < (Pal gp g v).card := Finset.card_pos.2 ⟨c, hc⟩
        omega
      · rintro ⟨w, hw, -⟩
        exact absurd hv hw.2.2.1
    · rw [(hfam i).2 ⟨v, hv⟩ c]
      constructor
      · rintro ⟨w, hw, e⟩
        refine ⟨w.1, hw, ?_⟩
        rw [fC_eq i v w.1 hv w.2]; exact e
      · rintro ⟨w, hw, e⟩
        obtain ⟨i', hx', hy'⟩ := hpart v w hw
        have : i' = i := by rw [hv] at hx'; exact (Option.some.inj hx').symm
        subst this
        refine ⟨⟨w, hy'⟩, hw, ?_⟩
        rw [← fC_eq i' v w hv hy']; exact e
  have hfJ : PCol (H \ Cg gp) (fun x y => g (Sum.inl x) (Sum.inl y)) := by
    refine ⟨fun v w h => hg.1.1 _ _ ((Jp_adj_inl gp v w).2 h), ?_⟩
    intro v w w' h h' e
    exact Sum.inl_injective (hg.1.2 _ _ _ ((Jp_adj_inl gp v w).2 h) ((Jp_adj_inl gp v w').2 h') e)
  have hJP : ∀ v w, (H \ Cg gp).Adj v w → g (Sum.inl v) (Sum.inl w) ∉ Pal gp g v := by
    intro v w h hc
    rw [mem_Pal] at hc
    exact hc ⟨Sum.inl w, (Jp_adj_inl gp v w).2 h, rfl⟩
  exact glue_E8 H (Cg gp) (Cg_le gp) hΔ (Pal gp g) fC _ hfC hP hfJ hJP

/-- **G2 + G3 on the direct-partition root, dense**, with the cell size `≤ 2Δ + 2` handed to the palettes -/
theorem stepG23_EDcD {N0 k Δ₁ N : ℕ} {ρ τ1 τA τP u2 uP w uR lR eR : ℝ} {δ γ s : Fin 3 → ℝ}
    (hDef : DefThmK N0 k)
    (hP : OverfullExplicit.Partition.EPart.PartitionThmEDense (θk k) ρ (x0k k) τ1 τA τP u2 uP w)
    (hR : OverfullExplicit.Leaves.RepairA.RepairRect uR lR eR Δ₁) (hB : BalanceThm)
    (hPal : ∀ b : Fin 3, PalTolEsD N (δ b) (brτD τ1 τA τP b) (γ b) (s b))
    (hK : EConstsD N0 k Δ₁ N ρ τ1 τA τP u2 uP w uR lR eR δ γ)
    (hC : ∀ b : Fin 3, CovOKD (δ b) (γ b) (s b) (brkD b)) : StepG23DAt N0 := by
  intro W _ _ H _ hN hm hd hnoiso hnc hmin hfeas
  obtain ⟨hS, hX⟩ := hDef W H hN hm hnoiso hnc hmin
  have hΔ0 : 0 < H.maxDegree := by omega
  have hΔr : (0 : ℝ) < H.maxDegree := by exact_mod_cast hΔ0
  have hmr : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hK.k0
  have hΔ₁ : Δ₁ ≤ H.maxDegree := by have := hK.N0Δ₁; omega
  have hNΔ : 2 ^ N ≤ H.maxDegree := by have := hK.N0N; omega
  have hΔ400 : (400 : ℝ) ≤ H.maxDegree := by
    have := hK.N0400
    have : 400 ≤ H.maxDegree := by omega
    exact_mod_cast this
  have hF : ∑ v, ((H.maxDegree : ℝ) - H.degree v) ≤ 3 / k * (H.maxDegree : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    have : (Fintype.card W : ℝ) * H.maxDegree ≤ 3 * H.maxDegree * H.maxDegree :=
      mul_le_mul_of_nonneg_right hmr.le hΔr.le
    nlinarith
  have hlow := lowSet_card_le hK.k0 hmr hX
  have hdn : 2 * (Fintype.card W : ℝ) ≤ (w + 2 * (1 - θk k - ρ - x0k k - u2)) * H.maxDegree := by
    rw [hK.hw]
    have : (Fintype.card W : ℝ) ≤ 2 * H.maxDegree + 2 := by exact_mod_cast hd
    nlinarith
  have finish : ∀ (b : Fin 3) {part : W → Option (Fin 5)} {bip : Fin 5 → Bool} {side : W → Bool}
      {σ m u : ℝ}, OutE H part bip side H.maxDegree (θk k) σ ρ (x0k k) (brτD τ1 τA τP b) m u →
      BrOK (3 / k) (θk k) σ ρ (x0k k) m u uR lR eR (δ b) (γ b) (2 ^ N) →
      brkD b ≤ OverfullExplicit.Partition.EPart.wcount part bip → False := by
    intro b part bip side σ m u hO hb hcnt
    obtain ⟨gp, hr, pk, hpart, hbipe⟩ :=
      goodPart_of_outE (N := N) hO hF (by exact_mod_cast hb) hΔ0 hm hΔ₁ hK.hl1 hNΔ
    obtain ⟨g, hg⟩ := boundary_stepE hR hB H hm hmin hfeas gp hr
    exact hnc (glue_stepEsD (hPal b) H gp pk hd
      (covP_of_countD gp pk (brkD b) (hC b) hd hΔ400 (by rw [hpart, hbipe]; exact hcnt)) g hg)
  have hone : ∀ (part : W → Option (Fin 5)) (bip : Fin 5 → Bool), (∃ v, part v ≠ none) →
      1 ≤ OverfullExplicit.Partition.EPart.wcount part bip := by
    intro part bip ⟨v, hv⟩
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hv
    unfold OverfullExplicit.Partition.EPart.wcount
    have hmem : i ∈ Finset.univ.filter (fun i : Fin 5 => ∃ v, part v = some i) := by
      simp; exact ⟨v, hi⟩
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) hmem)
    split_ifs <;> norm_num
  rcases hP W H hΔ0 hmr hlow hdn with ⟨p, bp, _, h⟩ | ⟨_, _, _, h, hc⟩ | ⟨_, _, _, h, hc⟩
  · exact finish 0 h hK.b0 (hone p bp h.hne)
  · exact finish 1 h hK.b1 hc
  · exact finish 2 h hK.b2 hc

/-- **Theorem B, dense, on the direct-partition root with D5 and dense cells**. -/
theorem largeBD_EcAD {N0 A k Δ₁ N : ℕ} {ρ τ1 τA τP u2 uP w uR lR eR : ℝ} {δ γ s : Fin 3 → ℝ}
    (hN65 : 65536 ≤ N0) (hA : 2 * A + 3 ≤ N0) (hV : VizingThm) (hDef : DefThmK (3 * A) k)
    (hP : OverfullExplicit.Partition.EPart.PartitionThmEDense (θk k) ρ (x0k k) τ1 τA τP u2 uP w)
    (hR : OverfullExplicit.Leaves.RepairA.RepairRect uR lR eR Δ₁) (hB : BalanceThm)
    (hPal : ∀ b : Fin 3, PalTolEsD N (δ b) (brτD τ1 τA τP b) (γ b) (s b))
    (hK : EConstsD (3 * A) k Δ₁ N ρ τ1 τA τP u2 uP w uR lR eR δ γ)
    (hC : ∀ b : Fin 3, CovOKD (δ b) (γ b) (s b) (brkD b)) : LargeBDAt N0 :=
  largeBDAt_of_stepsA hN65 (stepG1At_of_vizing hN65 hV) (stepG23_EDcD hDef hP hR hB hPal hK hC) hA

end OverfullExplicit.AsmWrap.Assembly
