import OverfullExplicit.Assembly
import OverfullExplicit.Partition.RootE
import OverfullExplicit.Partition.DefE
import OverfullExplicit.Partition.PartENum
import OverfullExplicit.Leaves.RepairA

/-!
# The direct-partition root

The root pipeline with a single partition:

* **one partition** (no reversible pruning): the direct-partition `PartitionThmE` hands an `OutE` branch, which
  becomes a `GoodPart` (`goodPart_of_outE`) with
  `hv = (θ + σ + x₀ + u)Δ`, `hu = (x₀ + u)Δ`, `hE = cE·Δ²`,
  `cE = 2F + (1 - 2ρ)(x₀ + u) + 2ρx₀ + 2m` (`F Δ² ≥ ∑(Δ - d)`, `F = 3/k` from `DefThmK`);
* **the repair** is the rectangular `RepairRect u λ ε Δ₁` (`RepOKR`, `repair_applyR`), applied to
  the one partition (`boundary_stepE`);
* **the palette count** is `PR_cnt_U` (C3): only vertices outside `U` are counted
  (`PaletteReadyU`: `≤ hE/Δ + 14`);
* **the palette** is the abstract `PalTolE N δ τ γ` (shores `Δ/4`, cut `τΔ²`, vertex tolerance `δΔ`,
  colour tolerance `γΔ`, cells of `< 3Δ` vertices, `Δ ≥ 2^N`): the form E2's supported transport
  and the palette assembly prove;
* `largeB_E`: `LargeBAt N0` from Vizing, `DefThmK N0 k`, `PartitionThmE`, `RepairRect`,
  balancing, four palettes (one per branch) and the numeric `EConsts`.
-/

namespace OverfullExplicit.AsmWrap.Assembly

open SimpleGraph
open OverfullExplicit.Leaves.B1.B1 (Cov)
open OverfullExplicit.Partition.EPart (OutE PartitionThmE lowSet θk x0k lowSet_card_le)

/-! ### The palette interface in `Δ` units -/

open Classical in
/-- the shore cut in `Δ` units: `e(X, W∖X) ≥ τΔ²` for shores `≥ Δ/4` -/
def ShoreCutD {V : Type} [Fintype V] (H : SimpleGraph V) (bip : Bool) (side : V → Bool) (Δ τ : ℝ) :
    Prop :=
  ∀ X ⊆ OverfullExplicit.Palette.Cut.CovW bip side, Δ / 4 ≤ X.card →
    Δ / 4 ≤ (OverfullExplicit.Palette.Cut.CovW bip side \ X).card →
    τ * Δ ^ 2 ≤ OverfullExplicit.Palette.Cut.eC H X (OverfullExplicit.Palette.Cut.CovW bip side \ X)

/-- **The palette theorem in `Δ` units** (the root interface): a cell on `< 3Δ` vertices with
`Δ ≥ 2^N`, the shore cut `τΔ²` (shores `Δ/4`), palettes of size `deg` missing at most `δΔ` colours,
and every colour missing at at most `γΔ` vertices (per side), side-balanced (bipartite) or even
(ordinary), has a proper `Δ`-edge-colouring realising the palettes. -/
def PalTolE (N : ℕ) (δ τ γ : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ →
    (bip → ∀ u v, H.Adj u v → side u ≠ side v) →
    ShoreCutD H bip side Δ τ →
    (∀ v, (P v).card = H.degree v ∧ (Δ : ℝ) ≤ (P v).card + δ * Δ) →
    (∀ c, if bip then {v | side v ∧ c ∈ P v}.ncard = {v | side v = false ∧ c ∈ P v}.ncard ∧
        ({v | side v ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ ∧
        ({v | side v = false ∧ c ∉ P v}.ncard : ℝ) ≤ γ * Δ
      else Even {v | c ∈ P v}.ncard ∧ ({v | c ∉ P v}.ncard : ℝ) ≤ γ * Δ) →
    ∃ f : V → V → Fin Δ, (∀ u v, H.Adj u v → f u v = f v u) ∧
      (∀ u v w, H.Adj u v → H.Adj u w → f u v = f u w → v = w) ∧
      ∀ v c, c ∈ P v ↔ ∃ w, H.Adj v w ∧ f v w = c

/-! ### The palette with a cell-cover bound (for the expansion of the transport) -/

/-- `PalTolE` with the extra hypothesis that the cell's cover has at most `sΔ` vertices (the
smaller shore is then `≤ sΔ/2`, which sets the transport's expansion `κ`:
`s ≈ 4.0` on the two-cell branch, `s ≈ 2.14` on the three-cell branch). -/
def PalTolEs (N : ℕ) (δ τ γ s : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (P : V → Finset (Fin Δ)) (bip : Bool) (side : V → Bool),
    2 ^ N ≤ Δ → (Fintype.card V : ℝ) < 3 * Δ →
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

/-- the palette constants of the one partition, in `Δ` units -/
structure PalOKE {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (N : ℕ) (δ τ γ : ℝ) : Prop where
  hcut : ∀ (i : Fin 5) (X : Finset (W × Bool)), X ⊆ CovP gp.part gp.bip gp.side i →
    (H.maxDegree : ℝ) / 4 ≤ X.card →
    (H.maxDegree : ℝ) / 4 ≤ (CovP gp.part gp.bip gp.side i \ X).card →
    τ * (H.maxDegree : ℝ) ^ 2 ≤
      ((X ×ˢ (CovP gp.part gp.bip gp.side i \ X)).filter
        (fun pq => H.Adj pq.1.1 pq.2.1 ∧ pq.1.2 ≠ pq.2.2)).card
  hvδ : gp.hv ≤ δ * H.maxDegree
  hbig : 2 ^ N ≤ H.maxDegree
  hpal : gp.hE / H.maxDegree + 14 ≤ γ * H.maxDegree

/-- what the palette needs from the colouring `g` of `J'` (C3 form): each colour covers at most
`hE/Δ + 14` vertices outside `U`; parities and side balance as in `PaletteReady`. -/
def PaletteReadyU {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree) :
    Prop :=
  PCol (Jp gp) g ∧
  (∀ c, (({v : W | gp.part v ≠ none ∧ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard : ℝ) ≤
    gp.hE / H.maxDegree + 14) ∧
  (∀ c i, gp.bip i = false →
    Even ({v : W | gp.part v = some i ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard) ∧
  (∀ c i, gp.bip i = true →
    ({v : W | gp.part v = some i ∧ gp.side v = true ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard =
    ({v : W | gp.part v = some i ∧ gp.side v = false ∧ ¬ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard)

open Classical in
lemma shoreCut_partE {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) {N : ℕ} {δ τ γ : ℝ} (pk : PalOKE gp N δ τ γ) (i : Fin 5) :
    ShoreCutD ((Cg gp).induce (PS gp i)) (gp.bip i) (fun v => gp.side v.1) H.maxDegree τ := by
  intro X hX h1 h2
  set C := OverfullExplicit.Palette.Cut.CovW (gp.bip i) (fun v : PS gp i => gp.side v.1) with hC
  let φ : PS gp i × Bool ↪ W × Bool := ⟨fun p => (p.1.1, p.2), fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2⟩
  have hmemC : ∀ p : PS gp i × Bool, p ∈ C ↔ (gp.bip i = true → p.2 = gp.side p.1.1) := by
    intro p
    simp [hC, OverfullExplicit.Palette.Cut.CovW]
  have hCmap : C.map φ = CovP gp.part gp.bip gp.side i := by
    ext q
    simp only [Finset.mem_map, CovP, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, (hmemC p).1 hp⟩
    · rintro ⟨hq1, hq2⟩
      exact ⟨(⟨q.1, hq1⟩, q.2), (hmemC _).2 hq2, rfl⟩
  have hsub : X.map φ ⊆ CovP gp.part gp.bip gp.side i := by
    rw [← hCmap]; exact Finset.map_subset_map.2 hX
  have hdiff : CovP gp.part gp.bip gp.side i \ X.map φ = (C \ X).map φ := by
    rw [← hCmap, Finset.map_sdiff]
  have key := pk.hcut i (X.map φ) hsub (by rw [Finset.card_map]; exact h1)
    (by rw [hdiff, Finset.card_map]; exact le_of_le_of_eq h2 (congrArg (fun s => ((Finset.card s : ℕ) : ℝ)) sdiff_inst_eq))
  refine key.trans (le_of_eq ?_)
  rw [hdiff]
  unfold OverfullExplicit.Palette.Cut.eC
  norm_cast
  symm
  refine Finset.card_bij (fun pq _ => (φ pq.1, φ pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
    obtain ⟨⟨hp, hq⟩, hadj⟩ := hpq
    refine ⟨⟨Finset.mem_map_of_mem _ hp,
      Finset.mem_map_of_mem _ (sdiff_inst_eq ▸ hq)⟩, ?_, hadj.2⟩
    exact ((Cg_adj_iff gp _ _).1 hadj.1).1
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (φ.injective h.1) (φ.injective h.2)
  · rintro ⟨a, b⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hq
    obtain ⟨⟨⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩, hadj, hne⟩ := hq
    subst hxa hyb
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hx, sdiff_inst_eq ▸ hy⟩, ?_, hne⟩
    have hxC := (hmemC x).1 (hX hx)
    have hyC := (hmemC y).1 (Finset.mem_sdiff.1 hy).1
    show (Cg gp).Adj x.1.1 y.1.1
    rw [Cg_adj_iff]
    refine ⟨hadj, by rw [x.1.2, y.1.2], by rw [x.1.2]; simp, ?_⟩
    intro j hj hb
    have hji : j = i := Option.some.inj (hj.symm.trans x.1.2)
    subst hji
    rw [← hxC hb, ← hyC hb]
    exact hne

open Classical in
/-- the cover of a part, seen inside the part, has the size of `CovP` -/
lemma covW_card_PS {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (i : Fin 5) :
    (OverfullExplicit.Palette.Cut.CovW (gp.bip i) (fun v : PS gp i => gp.side v.1)).card =
      (CovP gp.part gp.bip gp.side i).card := by
  set C := OverfullExplicit.Palette.Cut.CovW (gp.bip i) (fun v : PS gp i => gp.side v.1) with hC
  let φ : PS gp i × Bool ↪ W × Bool := ⟨fun p => (p.1.1, p.2), fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2⟩
  have hmemC : ∀ p : PS gp i × Bool, p ∈ C ↔ (gp.bip i = true → p.2 = gp.side p.1.1) := by
    intro p
    simp [hC, OverfullExplicit.Palette.Cut.CovW]
  have hCmap : C.map φ = CovP gp.part gp.bip gp.side i := by
    ext q
    simp only [Finset.mem_map, CovP, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, (hmemC p).1 hp⟩
    · rintro ⟨hq1, hq2⟩
      exact ⟨(⟨q.1, hq1⟩, q.2), (hmemC _).2 hq2, rfl⟩
  rw [← hCmap, Finset.card_map]

/-- the palette theorem applied to each part (the `PalTolEs` form of `part_colouring`) -/
theorem part_colouringEs {N : ℕ} {δ τ γ s : ℝ} (hPal : PalTolEs N δ τ γ s)
    {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (pk : PalOKE gp N δ τ γ)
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
  obtain ⟨f, hf1, hf2, hf3⟩ := key pk.hbig hcardV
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

/-- B-II in the `PalTolE` form: a `PaletteReadyU` colouring of `J'` extends to a `Δ`-colouring of `H` -/
theorem glue_stepEs {N : ℕ} {δ τ γ s : ℝ} (hPal : PalTolEs N δ τ γ s)
    {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (gp : GoodPart H) (pk : PalOKE gp N δ τ γ)
    (hcovs : ∀ i, ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ s * H.maxDegree)
    (g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree)
    (hg : PaletteReadyU gp g) : Colourable H H.maxDegree := by
  classical
  have hΔ : 0 < H.maxDegree := gp.hΔ0
  choose fam hfam using part_colouringEs hPal gp pk hcovs g hg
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

/-! ### The rectangular repair on the one partition -/

/-- the repair constants of the one partition for `RepairRect u λ ε Δ₁` -/
structure RepOKR {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) (uR lR eR : ℝ) (Δ₁ : ℕ) : Prop where
  hΔbig : Δ₁ ≤ H.maxDegree
  hlΔ : 1 ≤ lR * (H.maxDegree : ℝ)
  hvl : gp.hv ≤ lR * (H.maxDegree : ℝ)
  huU : gp.hu ≤ uR * (H.maxDegree : ℝ)
  hEe : gp.hE + gp.hu * H.maxDegree ≤ 2 * (eR * (H.maxDegree : ℝ) ^ 2)

section RepR
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {gp : GoodPart H} {lab : Fin 5 → Fin 4}

open Classical in
/-- applying the rectangular repair proposition to `J0` -/
theorem repair_applyR {uR lR eR : ℝ} {Δ₁ : ℕ}
    (hR : OverfullExplicit.Leaves.RepairA.RepairRect uR lR eR Δ₁) (hr : RepOKR gp uR lR eR Δ₁)
    (hl : LabOK gp lab) (hm : Fintype.card W < 3 * H.maxDegree)
    (hmin : ∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree)
    (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1)) :
    ∃ f, PCol (J0 gp) f ∧ ∀ c, GoodCol gp lab f c := by
  have hΔ0 : 0 < H.maxDegree := gp.hΔ0
  have key := hR H.maxDegree hr.hΔbig (W ⊕ Leaf H H.maxDegree) (J0 gp) (pl gp lab) (pp gp lab)
  refine key (J0_label_adj hl) (fun u hu => J0_pl_none_degree u hu) ?_ ?_ ?_
    (fun i => J0_parity hl i) ?_ ?_ ?_
  · have e : ({u : W ⊕ Leaf H H.maxDegree | pl gp lab u = none} : Set _) =
        Sum.inl '' ({v : W | gp.part v = none} : Set W) := by
      ext u
      rcases u with a | l
      · simp [pl]
      · simp [pl]
    rw [e, Set.ncard_image_of_injective _ Sum.inl_injective]
    have h1 : ((({v : W | gp.part v = none} : Set W).ncard : ℕ) : ℝ) ≤ gp.hu := gp.hU
    have h2 := hr.huU
    linarith
  · intro v hv
    have h2 := hr.hvl
    have h3 := hr.hlΔ
    rcases v with a | l
    · have := J0_degree_nonU gp a (fun h => hv ((pl_inl_none a).2 h))
      linarith
    · have : (J0 gp).degree (Sum.inr l) = 1 := bdry_degree_inr H H.maxDegree _ l
      rw [this]; simpa using h3
  · have hs := (J0 gp).sum_degrees_eq_twice_card_edges
    have h1 : (∑ p : W ⊕ Leaf H H.maxDegree, (((J0 gp).degree p : ℕ) : ℝ)) ≤
        ∑ p : W ⊕ Leaf H H.maxDegree, (((Jp gp).degree p : ℕ) : ℝ) :=
      Finset.sum_le_sum (fun p _ => by exact_mod_cast degree_mono_of_le (J0_le_Jp gp) p)
    have h2 := sum_deg_Jp_le gp
    have hs' : (∑ p : W ⊕ Leaf H H.maxDegree, (((J0 gp).degree p : ℕ) : ℝ)) =
        2 * (((J0 gp).edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast hs
    have h3 := hr.hEe
    linarith
  · obtain ⟨f, hf, hbad⟩ := J0_E7 hl hm hΔ0 hmin
    exact ⟨f, hf, hbad⟩
  · intro S I hc d hodd
    exact repair_cut_odd hl hfeas S I hc hodd
  · intro S I hc d heven v
    exact repair_cut_even hl hfeas S I hc heven v

end RepR

/-- B-I on the one partition: the rectangular repair, greedy insertion and balancing give a
colouring of `J'` ready for the palette (`PaletteReadyU`, the count `PR_cnt_U`). -/
theorem boundary_stepE {uR lR eR : ℝ} {Δ₁ : ℕ}
    (hR : OverfullExplicit.Leaves.RepairA.RepairRect uR lR eR Δ₁) (hB : BalanceThm)
    {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hm : Fintype.card W < 3 * H.maxDegree)
    (hmin : ∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree)
    (hfeas : ∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1))
    (gp : GoodPart H) (hr : RepOKR gp uR lR eR Δ₁) : ∃ g, PaletteReadyU gp g := by
  classical
  obtain ⟨lab, hl⟩ := exists_lab gp hm
  obtain ⟨f₁, hf₁, hgood⟩ := repair_applyR hR hr hl hm hmin hfeas
  obtain ⟨g₁, hg₁, -, -, hparG⟩ := OverfullExplicit.Leaves.Repair.RepairD.greedy _ (J0 gp) (Jp gp) f₁
    rfl (J0_le_Jp gp) hf₁ (fun u v h h' => by
      simpa only [OverfullExplicit.Leaves.Repair.RepairD.deg_eq_ncard] using greedy_deg hm u v h h')
  have hpar : ∀ c j, ({v | pl gp lab v = some j ∧ Cov (Jp gp) g₁ c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard % 2 =
      pp gp lab j % 2 := by
    intro c j
    have h1 : ({v | pl gp lab v = some j ∧ Cov (Jp gp) g₁ c v} : Set _).ncard % 2 =
        ({v | pl gp lab v = some j ∧ Cov (J0 gp) f₁ c v} : Set _).ncard % 2 :=
      hparG (fun v => pl gp lab v = some j) (fun u v h h' => by rw [new_edge_pl hl h h']) c
    have h2 := (hgood c).2 j
    omega
  obtain ⟨g₂, hg₂, hpar₂, hsg, hbal⟩ := balance_apply hB hl hg₁ hpar
  refine ⟨g₂, hg₂, PR_cnt_U gp hg₂ hbal, ?_, ?_⟩
  · intro c i hi
    by_cases hne : ∃ v0, gp.part v0 = some i
    · obtain ⟨v0, hv0⟩ := hne
      exact PR_ord hl hi hv0 c (hpar₂ c (lab i))
    · have : ({v : W | gp.part v = some i ∧ ¬ Cov (Jp gp) g₂ c (Sum.inl v)} : Set W) = ∅ := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, -⟩; exact hne ⟨v, h⟩
      rw [this]; simp
  · intro c i hi
    by_cases hne : ∃ v0, gp.part v0 = some i
    · obtain ⟨v0, hv0⟩ := hne
      have hj : signedF gp lab (lab i) = true := by
        unfold signedF; rw [decide_eq_true_iff]; exact ⟨i, rfl, hi, v0, hv0⟩
      exact PR_bip hl hi hv0 c (hsg (lab i) hj c)
    · have e1 : ({v : W | gp.part v = some i ∧ gp.side v = true ∧ ¬ Cov (Jp gp) g₂ c (Sum.inl v)} : Set W) = ∅ := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, -⟩; exact hne ⟨v, h⟩
      have e2 : ({v : W | gp.part v = some i ∧ gp.side v = false ∧ ¬ Cov (Jp gp) g₂ c (Sum.inl v)} : Set W) = ∅ := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, -⟩; exact hne ⟨v, h⟩
      rw [e1, e2]

/-! ### From the direct partition to the root -/

/-- the deficiency coefficient of a branch: `hE = cE Δ²` -/
noncomputable def cE (F ρ x0 m u : ℝ) : ℝ := 2 * F + (1 - 2 * ρ) * (x0 + u) + (2 * ρ * x0 + 2 * m)

/-- **The numeric side conditions of one branch** (exact; all in units of `Δ`, `Δ²`):
the partition branch `(θ, σ, ρ, x₀, m, u)` with `∑(Δ - d) ≤ FΔ²`, the repair `RepairRect uR lR eR Δ₁`
and the palette `PalTolE N δ τ γ` at threshold `Δ ≥ ΔP`. -/
structure BrOK (F θ σ ρ x0 m u uR lR eR δ γ ΔP : ℝ) : Prop where
  hv0 : 0 ≤ θ + σ + x0 + u
  hv4 : 4 * (θ + σ + x0 + u) ≤ 1
  hρ : 2 * ρ ≤ 1
  hu0 : 0 ≤ x0 + u
  hm0 : 0 ≤ 2 * ρ * x0 + 2 * m
  huR : x0 + u ≤ uR
  hlR : θ + σ + x0 + u ≤ lR
  heR : cE F ρ x0 m u + (x0 + u) ≤ 2 * eR
  hδ : θ + σ + x0 + u ≤ δ
  hΔP : 0 < ΔP
  hγ : cE F ρ x0 m u + 14 / ΔP ≤ γ

open Classical in
/-- **An `OutE` branch is a `GoodPart`** with `hv = (θ+σ+x₀+u)Δ`, `hu = (x₀+u)Δ`, `hE = cE Δ²`,
together with its repair constants (`RepOKR`) and palette constants (`PalOKE`). -/
theorem goodPart_of_outE {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {part : W → Option (Fin 5)} {bip : Fin 5 → Bool} {side : W → Bool}
    {F θ σ ρ x0 τ m u uR lR eR δ γ : ℝ} {Δ₁ N : ℕ}
    (hO : OutE H part bip side H.maxDegree θ σ ρ x0 τ m u)
    (hF : ∑ v, ((H.maxDegree : ℝ) - H.degree v) ≤ F * (H.maxDegree : ℝ) ^ 2)
    (hK : BrOK F θ σ ρ x0 m u uR lR eR δ γ (2 ^ N))
    (hΔ0 : 0 < H.maxDegree) (hm : Fintype.card W < 3 * H.maxDegree)
    (hΔ₁ : Δ₁ ≤ H.maxDegree) (hl1 : 1 ≤ lR * (Δ₁ : ℝ)) (hN : 2 ^ N ≤ H.maxDegree) :
    ∃ gp : GoodPart H, RepOKR gp uR lR eR Δ₁ ∧ PalOKE gp N δ τ γ ∧ gp.part = part ∧ gp.bip = bip := by
  have hΔr : (0 : ℝ) < (H.maxDegree : ℝ) := by exact_mod_cast hΔ0
  have hmr : (Fintype.card W : ℝ) < 3 * (H.maxDegree : ℝ) := by exact_mod_cast hm
  have hΔ₁r : (Δ₁ : ℝ) ≤ (H.maxDegree : ℝ) := by exact_mod_cast hΔ₁
  have hNr : (2 : ℝ) ^ N ≤ (H.maxDegree : ℝ) := by exact_mod_cast hN
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  set Ucard : ℝ := (({v | part v = none} : Set W).ncard : ℝ) with hUc
  have hU0 : 0 ≤ Ucard := Nat.cast_nonneg _
  have hU := hO.hU
  have hS0 : 0 ≤ ∑ v, (Δ - H.degree v) := by
    refine Finset.sum_nonneg (fun v _ => ?_)
    have : (H.degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast H.degree_le_maxDegree v
    linarith
  -- the deficiency bound `hE = cE Δ²`
  have hdefE : (∑ v ∈ Finset.univ.filter (fun v => part v ≠ none),
      (Δ - ∑ w, AM H part bip side v w)) + ∑ v, (Δ - H.degree v) ≤
      cE F ρ x0 m u * Δ ^ 2 := by
    have h1 := hO.hdef
    have h2 : (1 - 2 * ρ) * Ucard * Δ ≤ (1 - 2 * ρ) * ((x0 + u) * Δ) * Δ := by
      have : 0 ≤ 1 - 2 * ρ := by linarith [hK.hρ]
      have := mul_le_mul_of_nonneg_left hU this
      exact mul_le_mul_of_nonneg_right this hΔr.le
    have e : cE F ρ x0 m u * Δ ^ 2 = 2 * (F * Δ ^ 2) + (1 - 2 * ρ) * ((x0 + u) * Δ) * Δ +
        (2 * ρ * x0 + 2 * m) * Δ ^ 2 := by unfold cE; ring
    rw [e]
    exact h1.trans (by linarith)
  have hv4 := hK.hv4
  have hv0' : 0 ≤ (θ + σ + x0 + u) * Δ := mul_nonneg hK.hv0 hΔr.le
  let gp : GoodPart H :=
    { part := part, bip := bip, side := side
      hv := (θ + σ + x0 + u) * Δ
      hu := (x0 + u) * Δ
      hE := cE F ρ x0 m u * Δ ^ 2
      hv0 := hv0'
      hU := hU
      hne := hO.hne
      hdeg := by
        intro v hv
        refine le_trans ?_ (hO.hdeg v hv)
        have : Ucard ≤ (x0 + u) * Δ := hU
        nlinarith
      hdef := hdefE
      h6 := by nlinarith
      hΔ0 := hΔ0
      hm3 := hm
      hsmall := by nlinarith }
  refine ⟨gp, ?_, ?_, rfl, rfl⟩
  · have hlR0 : 0 ≤ lR := le_trans hK.hv0 hK.hlR
    refine ⟨hΔ₁, ?_, ?_, ?_, ?_⟩
    · exact hl1.trans (mul_le_mul_of_nonneg_left hΔ₁r hlR0)
    · exact mul_le_mul_of_nonneg_right hK.hlR hΔr.le
    · exact mul_le_mul_of_nonneg_right hK.huR hΔr.le
    · show cE F ρ x0 m u * Δ ^ 2 + (x0 + u) * Δ * Δ ≤ 2 * (eR * Δ ^ 2)
      have := mul_le_mul_of_nonneg_right hK.heR (sq_nonneg Δ)
      nlinarith
  · refine ⟨hO.hcut, mul_le_mul_of_nonneg_right hK.hδ hΔr.le, hN, ?_⟩
    show cE F ρ x0 m u * Δ ^ 2 / Δ + 14 ≤ γ * Δ
    have e : cE F ρ x0 m u * Δ ^ 2 / Δ = cE F ρ x0 m u * Δ := by field_simp
    rw [e]
    have hP0 : (0 : ℝ) < 2 ^ N := by positivity
    have h14 : 14 ≤ 14 / (2 : ℝ) ^ N * Δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hP0]; nlinarith
    have := mul_le_mul_of_nonneg_right hK.hγ hΔr.le
    nlinarith

/-- the cut of branch `b` -/
def brτ (τ1 τ2 τP τ3 : ℝ) : Fin 4 → ℝ := ![τ1, τ2, τP, τ3]

/-! ### Cell sizes from the deficiency (the cover bound `s` of `PalTolEs`) -/

section CellSize
variable {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

open Classical in
/-- the labelled degree of a parted vertex is at most the number of its cell-mates on the
admissible side (`≤ |C_i ∖ {v}|`, resp. the other side of a bipartite cell) -/
lemma Cg_deg_le_cell (gp : GoodPart H) (i : Fin 5) (v : W) (hv : gp.part v = some i) :
    (Cg gp).degree v ≤ (Finset.univ.filter fun w => gp.part w = some i ∧ w ≠ v ∧
      (gp.bip i = true → gp.side w ≠ gp.side v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  obtain ⟨h1, h2, h3, h4⟩ := hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by rw [← h2, hv], fun h => H.loopless.irrefl _ (h ▸ h1), fun hb => (h4 i hv hb).symm⟩

open Classical in
/-- the deficiency of one cell: `∑_{v ∈ C_i} (Δ - d_A v) ≤ hE` -/
lemma cell_def_le (gp : GoodPart H) (i : Fin 5) :
    ∑ v ∈ Finset.univ.filter (fun v => gp.part v = some i),
      ((H.maxDegree : ℝ) - (Cg gp).degree v) ≤ gp.hE := by
  have hdef := gp.hdef
  have hnn : ∀ v, 0 ≤ (H.maxDegree : ℝ) - (Cg gp).degree v := by
    intro v
    have := degree_split H (Cg gp) (Cg_le gp) v
    have := H.degree_le_maxDegree v
    have : (Cg gp).degree v ≤ H.maxDegree := by omega
    have : ((Cg gp).degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast this
    linarith
  have h1 : ∑ v ∈ Finset.univ.filter (fun v => gp.part v = some i),
      ((H.maxDegree : ℝ) - (Cg gp).degree v) ≤
      ∑ v ∈ Finset.univ.filter (fun v => gp.part v ≠ none),
      ((H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w) := by
    simp_rw [AM_sum_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hnn v)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hv]; simp
  have h2 : 0 ≤ ∑ v, ((H.maxDegree : ℝ) - H.degree v) := by
    refine Finset.sum_nonneg (fun v _ => ?_)
    have : (H.degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast H.degree_le_maxDegree v
    linarith
  linarith

/-- the real core: `x (Δ - y) ≤ cΔ²` with `x ≥ (1-δ)Δ` gives `y ≥ (1 - c/(1-δ))Δ` -/
lemma side_ge_real {Δ x y c δ : ℝ} (hΔ : 0 < Δ) (hδ : δ < 1) (hx : (1 - δ) * Δ ≤ x)
    (h : x * (Δ - y) ≤ c * Δ ^ 2) (hc : 0 ≤ c) : (1 - c / (1 - δ)) * Δ ≤ y := by
  have h1δ : 0 < 1 - δ := by linarith
  by_cases hy : Δ ≤ y
  · have : 0 ≤ c / (1 - δ) := div_nonneg hc h1δ.le
    nlinarith
  · push Not at hy
    have h2 : (1 - δ) * Δ * (Δ - y) ≤ c * Δ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hx (by linarith)) h
    have h3 : (Δ - y) ≤ c / (1 - δ) * Δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1δ]; nlinarith
    nlinarith

open Classical in
/-- **every used cell has `≥ (1 - c/(1-δ))Δ` vertices** when `hE ≤ cΔ²`, `hv ≤ δΔ`, `δ < 1` -/
lemma cell_card_ge (gp : GoodPart H) {c δ : ℝ} (hc : 0 ≤ c) (hδ : δ < 1)
    (hE : gp.hE ≤ c * (H.maxDegree : ℝ) ^ 2) (hvδ : gp.hv ≤ δ * H.maxDegree)
    (i : Fin 5) (v0 : W) (hv0 : gp.part v0 = some i) :
    (if gp.bip i = true then (2 : ℝ) else 1) * ((1 - c / (1 - δ)) * H.maxDegree) ≤
      ((Finset.univ.filter fun v => gp.part v = some i).card : ℝ) := by
  have hΔ : (0 : ℝ) < H.maxDegree := by exact_mod_cast gp.hΔ0
  set Δ : ℝ := (H.maxDegree : ℝ) with hΔdef
  set C := Finset.univ.filter fun v => gp.part v = some i with hC
  have hdefC := cell_def_le gp i
  have hdegge : ∀ v ∈ C, (1 - δ) * Δ ≤ (Cg gp).degree v := by
    intro v hv
    have hv' : gp.part v = some i := (Finset.mem_filter.mp hv).2
    have := Cg_deg_ge gp v (by rw [hv']; simp)
    linarith
  by_cases hb : gp.bip i = true
  · -- bipartite: the side of `v0` sees the other side
    set t := gp.side v0 with ht
    set S := C.filter fun v => gp.side v = t with hS
    set T := C.filter fun v => gp.side v ≠ t with hT
    have hle : ∀ v ∈ S, ((Cg gp).degree v : ℝ) ≤ T.card := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hvi : gp.part v = some i := (Finset.mem_filter.mp hv'.1).2
      have h1 := Cg_deg_le_cell gp i v hvi
      have hsub : (Finset.univ.filter fun w => gp.part w = some i ∧ w ≠ v ∧
          (gp.bip i = true → gp.side w ≠ gp.side v)) ⊆ T := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT, hC] at hw ⊢
        exact ⟨hw.1, by rw [← hv'.2]; exact hw.2.2 hb⟩
      exact_mod_cast h1.trans (Finset.card_le_card hsub)
    have hle' : ∀ v ∈ T, ((Cg gp).degree v : ℝ) ≤ S.card := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hvi : gp.part v = some i := (Finset.mem_filter.mp hv'.1).2
      have h1 := Cg_deg_le_cell gp i v hvi
      have hsub : (Finset.univ.filter fun w => gp.part w = some i ∧ w ≠ v ∧
          (gp.bip i = true → gp.side w ≠ gp.side v)) ⊆ S := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS, hC] at hw ⊢
        refine ⟨hw.1, ?_⟩
        have := hw.2.2 hb
        cases h1 : gp.side w <;> cases h2 : gp.side v <;> cases h3 : t <;> simp_all
      exact_mod_cast h1.trans (Finset.card_le_card hsub)
    have hv0S : v0 ∈ S := by simp [hS, hC, hv0, ht]
    -- `T` is nonempty: `v0` has a labelled neighbour
    have hT0 : (1 - δ) * Δ ≤ T.card := (hdegge v0 (Finset.mem_filter.mp hv0S).1).trans (hle v0 hv0S)
    have hTne : T.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hT0
      simp at hT0
      have : (0 : ℝ) < (1 - δ) * Δ := mul_pos (by linarith) hΔ
      linarith
    obtain ⟨w0, hw0⟩ := hTne
    have hSge : (1 - δ) * Δ ≤ S.card := (hdegge w0 (Finset.mem_filter.mp hw0).1).trans (hle' w0 hw0)
    have hsumS : (S.card : ℝ) * (Δ - T.card) ≤ c * Δ ^ 2 := by
      have h1 : ∑ v ∈ S, (Δ - ((Cg gp).degree v : ℝ)) ≤ gp.hE := by
        refine le_trans ?_ hdefC
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => ?_)
        have := degree_split H (Cg gp) (Cg_le gp) v
        have := H.degree_le_maxDegree v
        have : (Cg gp).degree v ≤ H.maxDegree := by omega
        have : ((Cg gp).degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast this
        linarith
      have h2 : (S.card : ℝ) * (Δ - T.card) ≤ ∑ v ∈ S, (Δ - ((Cg gp).degree v : ℝ)) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ (fun v hv => by linarith [hle v hv])
      linarith
    have hTge := side_ge_real hΔ hδ hSge hsumS hc
    have hsumT : (T.card : ℝ) * (Δ - S.card) ≤ c * Δ ^ 2 := by
      have h1 : ∑ v ∈ T, (Δ - ((Cg gp).degree v : ℝ)) ≤ gp.hE := by
        refine le_trans ?_ hdefC
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => ?_)
        have := degree_split H (Cg gp) (Cg_le gp) v
        have := H.degree_le_maxDegree v
        have : (Cg gp).degree v ≤ H.maxDegree := by omega
        have : ((Cg gp).degree v : ℝ) ≤ H.maxDegree := by exact_mod_cast this
        linarith
      have h2 : (T.card : ℝ) * (Δ - S.card) ≤ ∑ v ∈ T, (Δ - ((Cg gp).degree v : ℝ)) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ (fun v hv => by linarith [hle' v hv])
      linarith
    have hSge' := side_ge_real hΔ hδ hT0 hsumT hc
    have hST : S.card + T.card = C.card := by
      rw [hS, hT]; exact Finset.card_filter_add_card_filter_not _
    have hST' : (S.card : ℝ) + T.card = C.card := by exact_mod_cast hST
    rw [if_pos hb]
    linarith
  · -- ordinary: `d_A v ≤ |C| - 1`
    have hle : ∀ v ∈ C, ((Cg gp).degree v : ℝ) ≤ C.card := by
      intro v hv
      have hvi : gp.part v = some i := (Finset.mem_filter.mp hv).2
      have h1 := Cg_deg_le_cell gp i v hvi
      have hsub : (Finset.univ.filter fun w => gp.part w = some i ∧ w ≠ v ∧
          (gp.bip i = true → gp.side w ≠ gp.side v)) ⊆ C := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hC] at hw ⊢
        exact hw.1
      exact_mod_cast h1.trans (Finset.card_le_card hsub)
    have hv0C : v0 ∈ C := by simp [hC, hv0]
    have hCge : (1 - δ) * Δ ≤ C.card := (hdegge v0 hv0C).trans (hle v0 hv0C)
    have hsumC : (C.card : ℝ) * (Δ - C.card) ≤ c * Δ ^ 2 := by
      have h2 : (C.card : ℝ) * (Δ - C.card) ≤ ∑ v ∈ C, (Δ - ((Cg gp).degree v : ℝ)) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ (fun v hv => by linarith [hle v hv])
      linarith
    rw [if_neg hb, one_mul]
    exact side_ge_real hΔ hδ hCge hsumC hc

open Classical in
/-- **the cover bound**: with weighted cell count `wcount ≥ k` (a bipartite part counts twice), each
cell of `≥ w_i aΔ` vertices, every cover has `≤ 2(n - (k-1)aΔ)` vertices -/
lemma covP_le_wcells (gp : GoodPart H) {a : ℝ} (k : ℕ) (ha : 0 ≤ a)
    (hcell : ∀ i v0, gp.part v0 = some i → (if gp.bip i = true then (2 : ℝ) else 1) *
      (a * H.maxDegree) ≤ ((Finset.univ.filter fun v => gp.part v = some i).card : ℝ))
    (hk : k ≤ OverfullExplicit.Partition.EPart.wcount gp.part gp.bip) (i : Fin 5) :
    ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤
      2 * ((Fintype.card W : ℝ) - ((k : ℝ) - 1) * (a * H.maxDegree)) := by
  set U := Finset.univ.filter fun i : Fin 5 => ∃ v, gp.part v = some i with hU
  set Cc : Fin 5 → Finset W := fun j => Finset.univ.filter fun v => gp.part v = some j with hCc
  set w : Fin 5 → ℝ := fun j => if gp.bip j = true then (2 : ℝ) else 1 with hw
  set A : ℝ := a * H.maxDegree with hA
  have hA0 : 0 ≤ A := mul_nonneg ha (Nat.cast_nonneg _)
  have hwc : (OverfullExplicit.Partition.EPart.wcount gp.part gp.bip : ℝ) = ∑ j ∈ U, w j := by
    unfold OverfullExplicit.Partition.EPart.wcount
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hw]
  have hdisj : ∀ j ∈ (Finset.univ : Finset (Fin 5)), ∀ j' ∈ (Finset.univ : Finset (Fin 5)), j ≠ j' →
      Disjoint (Cc j) (Cc j') := by
    intro j _ j' _ hjj
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [hCc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; exact hjj (Option.some.inj h2)
  have hsum : ∑ j, ((Cc j).card : ℝ) ≤ Fintype.card W := by
    have := Finset.card_biUnion hdisj
    have h2 := Finset.card_le_univ (Finset.univ.biUnion Cc)
    rw [this] at h2
    exact_mod_cast h2
  have hge : ∀ j ∈ U, w j * A ≤ ((Cc j).card : ℝ) := by
    intro j hj
    obtain ⟨v, hv⟩ := (by simpa [hU] using hj : ∃ v, gp.part v = some j)
    exact hcell j v hv
  have hsumU : ∑ j ∈ U, ((Cc j).card : ℝ) ≤ Fintype.card W :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.cast_nonneg _)) hsum
  have hall : (∑ j ∈ U, w j) * A ≤ Fintype.card W := by
    rw [Finset.sum_mul]; exact (Finset.sum_le_sum hge).trans hsumU
  have hk' : (k : ℝ) ≤ ∑ j ∈ U, w j := by rw [← hwc]; exact_mod_cast hk
  have hw1 : ∀ j, 1 ≤ w j := fun j => by simp only [hw]; split_ifs <;> norm_num
  by_cases hi : i ∈ U
  · have hrest : ((Cc i).card : ℝ) + (∑ j ∈ U.erase i, w j) * A ≤ Fintype.card W := by
      have h1 : (∑ j ∈ U.erase i, w j) * A ≤ ∑ j ∈ U.erase i, ((Cc j).card : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun j hj => hge j (Finset.mem_of_mem_erase hj))
      have h2 : ((Cc i).card : ℝ) + ∑ j ∈ U.erase i, ((Cc j).card : ℝ) = ∑ j ∈ U, ((Cc j).card : ℝ) :=
        Finset.add_sum_erase U (fun j => ((Cc j).card : ℝ)) hi
      linarith
    have hsplit : w i + ∑ j ∈ U.erase i, w j = ∑ j ∈ U, w j := Finset.add_sum_erase U w hi
    by_cases hb : gp.bip i = true
    · -- bipartite: the cover is one copy per vertex
      have hcov : (CovP gp.part gp.bip gp.side i).card ≤ (Cc i).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          simp only [CovP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
          simp [hCc, hp.1]
        · intro p hp q hq h
          simp only [CovP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
          exact Prod.ext h (by rw [hp.2 hb, hq.2 hb, h])
      have hcovr : ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ (Cc i).card := by exact_mod_cast hcov
      have hwi : w i = 2 := by simp [hw, hb]
      nlinarith
    · have hcov : (CovP gp.part gp.bip gp.side i).card ≤ 2 * (Cc i).card := by
        have hsub : CovP gp.part gp.bip gp.side i ⊆ (Cc i) ×ˢ (Finset.univ : Finset Bool) := by
          intro p hp
          simp only [CovP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hCc, hp.1]
        have := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
        omega
      have hcovr : ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ 2 * (Cc i).card := by exact_mod_cast hcov
      have hwi : w i = 1 := by simp [hw, hb]
      nlinarith
  · have hempty : CovP gp.part gp.bip gp.side i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [CovP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hi (by simp [hU]; exact ⟨p.1, hp.1⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    nlinarith

end CellSize

/-! ### The root with the cell counts (sharper cover bound `s` per branch) -/

/-- the number of used cells guaranteed on branch `b` -/
def brk : Fin 4 → ℕ := ![1, 2, 2, 3]

/-- the cover numerics of branch `b`: `a = 1 - γ/(1-δ) ≥ 0` and `2(3 - (k-1)a) ≤ s` -/
structure CovOK (δ γ s : ℝ) (k : ℕ) : Prop where
  hδ : δ < 1
  hγ : 0 ≤ γ
  ha : 0 ≤ 1 - γ / (1 - δ)
  hs : 2 * (3 - ((k : ℝ) - 1) * (1 - γ / (1 - δ))) ≤ s

open Classical in
/-- the cover bound of every part from the cell count -/
lemma covP_of_count {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) {N : ℕ} {δ τ γ s : ℝ} (pk : PalOKE gp N δ τ γ) (k : ℕ) (hc : CovOK δ γ s k)
    (hk : k ≤ OverfullExplicit.Partition.EPart.wcount gp.part gp.bip) (i : Fin 5) :
    ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ s * H.maxDegree := by
  have hΔ : (0 : ℝ) < H.maxDegree := by exact_mod_cast gp.hΔ0
  have hE : gp.hE ≤ γ * (H.maxDegree : ℝ) ^ 2 := by
    have h := pk.hpal
    have h1 : gp.hE / H.maxDegree ≤ γ * H.maxDegree := by linarith
    rw [div_le_iff₀ hΔ] at h1; nlinarith
  have hcell := fun j v0 hv0 => cell_card_ge gp hc.hγ hc.hδ hE pk.hvδ j v0 hv0
  have h := covP_le_wcells gp k hc.ha hcell hk i
  have hn : (Fintype.card W : ℝ) < 3 * H.maxDegree := by exact_mod_cast gp.hm3
  have hs := hc.hs
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have : 2 * ((Fintype.card W : ℝ) - ((k : ℝ) - 1) * ((1 - γ / (1 - δ)) * H.maxDegree)) ≤
      2 * (3 - ((k : ℝ) - 1) * (1 - γ / (1 - δ))) * H.maxDegree := by nlinarith
  nlinarith

/-- the dense cover numerics (`n ≤ 2Δ + 2`, `Δ ≥ 400`): `2(2 - (k-1)a) + 1/100 ≤ s` -/
structure CovOKD (δ γ s : ℝ) (k : ℕ) : Prop where
  hδ : δ < 1
  hγ : 0 ≤ γ
  ha : 0 ≤ 1 - γ / (1 - δ)
  hs : 2 * (2 - ((k : ℝ) - 1) * (1 - γ / (1 - δ))) + 1 / 100 ≤ s

open Classical in
/-- the dense cover bound -/
lemma covP_of_countD {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) {N : ℕ} {δ τ γ s : ℝ} (pk : PalOKE gp N δ τ γ) (k : ℕ) (hc : CovOKD δ γ s k)
    (hd : Fintype.card W ≤ 2 * H.maxDegree + 2) (hΔ400 : (400 : ℝ) ≤ H.maxDegree)
    (hk : k ≤ OverfullExplicit.Partition.EPart.wcount gp.part gp.bip) (i : Fin 5) :
    ((CovP gp.part gp.bip gp.side i).card : ℝ) ≤ s * H.maxDegree := by
  have hΔ : (0 : ℝ) < H.maxDegree := by exact_mod_cast gp.hΔ0
  have hE : gp.hE ≤ γ * (H.maxDegree : ℝ) ^ 2 := by
    have h := pk.hpal
    have h1 : gp.hE / H.maxDegree ≤ γ * H.maxDegree := by linarith
    rw [div_le_iff₀ hΔ] at h1; nlinarith
  have hcell := fun j v0 hv0 => cell_card_ge gp hc.hγ hc.hδ hE pk.hvδ j v0 hv0
  have h := covP_le_wcells gp k hc.ha hcell hk i
  have hn : (Fintype.card W : ℝ) ≤ 2 * H.maxDegree + 2 := by exact_mod_cast hd
  have hs := hc.hs
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : 2 * ((Fintype.card W : ℝ) - ((k : ℝ) - 1) * ((1 - γ / (1 - δ)) * H.maxDegree)) ≤
      (2 * (2 - ((k : ℝ) - 1) * (1 - γ / (1 - δ))) + 1 / 100) * H.maxDegree := by nlinarith
  nlinarith

/-! ### The dense root (1-factorization: `n ≤ 2Δ + 2`) -/

/-- `LargeBAt` restricted to dense graphs `|V| ≤ 2Δ + 2` (the 1-factorization case) -/
def LargeBDAt (N0 : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N0 ≤ Fintype.card V → Fintype.card V ≤ 2 * G.maxDegree + 2 →
    Fintype.card V < 3 * G.maxDegree →
    (∀ X : Finset V, Odd X.card →
      ((X ×ˢ X).filter (fun p => G.Adj p.1 p.2)).card ≤ G.maxDegree * (X.card - 1)) →
    Nonempty (G.lineGraph.Coloring (Fin G.maxDegree))

/-- `StepG23At` restricted to dense critical graphs -/
def StepG23DAt (N0 : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    N0 < 3 * H.maxDegree → Fintype.card W < 3 * H.maxDegree → Fintype.card W ≤ 2 * H.maxDegree + 2 →
    (∀ v, 0 < H.degree v) → ¬ Colourable H H.maxDegree →
    (∀ e ∈ H.edgeSet, Colourable (H.deleteEdges {e}) H.maxDegree) →
    (∀ X : Finset W, Odd X.card →
      ((X ×ˢ X).filter (fun p => H.Adj p.1 p.2)).card ≤ H.maxDegree * (X.card - 1)) →
    False

/-- general 1-factorization from the dense `LargeBDAt` -/
theorem oneFactor_generalD {N0 : ℕ} (hN65 : 65536 ≤ N0) (hL : LargeBDAt N0) (n d : ℕ)
    (hd : 2 * ((n + 1) / 2) - 1 ≤ d) (hN : N0 ≤ 2 * n)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree d) :
    Nonempty (G.lineGraph.Coloring (Fin d)) := by
  have h65 := hN65
  have hn : 0 < n := by omega
  haveI : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hmax := maxDegree_of_regular G hG
  have hcard : Fintype.card (Fin (2 * n)) = 2 * n := Fintype.card_fin _
  have hfe := reg_feasible G hG (by rw [hcard]; exact even_two_mul n)
    (fun X hX => by
      rw [hcard]
      obtain ⟨a, ha⟩ := hX
      omega)
  have := hL (Fin (2 * n)) G (by rw [hcard]; exact hN) (by rw [hcard, hmax]; omega)
    (by rw [hcard, hmax]; omega) (by intro X hX; rw [hmax]; exact hfe X hX)
  rw [hmax] at this
  exact this

/-- the cut of dense branch `b` -/
def brτD (τ1 τA τP : ℝ) : Fin 3 → ℝ := ![τ1, τA, τP]
/-- the number of used cells on dense branch `b` -/
def brkD : Fin 3 → ℕ := ![1, 2, 2]

/-- the numerics of the dense direct-partition root -/
structure EConstsD (N0 k Δ₁ N : ℕ) (ρ τ1 τA τP u2 uP w uR lR eR : ℝ) (δ γ : Fin 3 → ℝ) : Prop where
  k0 : 0 < k
  N0Δ₁ : 3 * Δ₁ ≤ N0
  N0N : 3 * 2 ^ N ≤ N0
  N0400 : 1200 ≤ N0
  hl1 : 1 ≤ lR * (Δ₁ : ℝ)
  hw : (w + 2 * (1 - θk k - ρ - x0k k - u2)) = 401 / 100
  b0 : BrOK (3 / k) (θk k) 0 ρ (x0k k) 0 0 uR lR eR (δ 0) (γ 0) (2 ^ N)
  b1 : BrOK (3 / k) (θk k) ρ ρ (x0k k) (τ1 / 2) u2 uR lR eR (δ 1) (γ 1) (2 ^ N)
  b2 : BrOK (3 / k) (θk k) ρ ρ (x0k k) τ1 uP uR lR eR (δ 2) (γ 2) (2 ^ N)

end OverfullExplicit.AsmWrap.Assembly
