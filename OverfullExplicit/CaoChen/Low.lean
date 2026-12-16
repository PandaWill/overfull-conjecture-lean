/-
Caochen low range: LOW(d) (Cao, thesis Theorem 1.3 / Proposition A, with some
repairs), from the Apache fork lemma (Toolkit2.lean).

Part of the Cao-Chen formalisation of this project (bespoke code, Apache-2.0 compatible).
-/
import OverfullExplicit.CaoChen.MidUpper

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# Caochen low range (K12 = LOW(d), LW0-LW4, K13)

Notation: `x y` is the hole, `u` = `y_α` (the `α`-neighbour of `y`), small = degree `≤ d`.
* LW1 (`card_small_nbrs`, `card_small_closed`), LW0 (`lw0`);
* LW2 (`lw2`): the small vertices at distance 1 or 2 from `u` are covered;
* LW3 (`lw3`): a colouring with an arm set `M` having `d + 2` distinct middle vertices;
* LW4 (`lw4`): a fork, contradicting the fork lemma (`fork_lemma'`);
* `low_pec` (LOW in PEC form) and `low_site` (the leaf statement).
-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Small vertices near a vertex (LW1 = K3') -/

/-- Every neighbour `w` of `v` has `d(w) ≥ Δ - d(v) + 2` (VAL). -/
theorem degree_nbr_ge (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {v w : V} (h : G.Adj v w) : G.maxDegree + 2 ≤ G.degree v + G.degree w := by
  obtain ⟨c, hcm⟩ := exists_colMinus_of_colorable h.symm (hcrit w v h.symm)
  have hv := val hG hcm
  have hsub : ((G.neighborFinset w).filter fun z => z ≠ v ∧ G.degree z = G.maxDegree) ⊆
      (G.neighborFinset w).erase v := fun z hz => by
    simp only [mem_filter] at hz
    exact mem_erase.2 ⟨hz.2.1, hz.1⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 h.symm), card_neighborFinset_eq_degree] at h1
  have h3 : 0 < G.degree w := (G.degree_pos_iff_exists_adj w).2 ⟨v, h.symm⟩
  omega

/-- A neighbour of a small vertex is not small. -/
theorem nbr_not_small (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hΔ : 2 * d ≤ G.maxDegree) {v w : V} (h : G.Adj v w) (hv : G.degree v ≤ d) :
    d < G.degree w := by
  have := degree_nbr_ge hG hcrit h
  omega

/-- **LW1** (open form): `|N(v) ∩ T| ≤ d - 1`. -/
theorem card_small_nbrs (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hd : 1 ≤ d) (hΔ : 2 * d ≤ G.maxDegree) (v : V) :
    #((G.neighborFinset v).filter fun w => G.degree w ≤ d) ≤ d - 1 := by
  by_cases hne : ((G.neighborFinset v).filter fun w => G.degree w ≤ d).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  obtain ⟨s, hs⟩ := hne
  simp only [mem_filter, mem_neighborFinset] at hs
  obtain ⟨c, hcm⟩ := exists_colMinus_of_colorable hs.1 (hcrit v s hs.1)
  have hv := val hG hcm
  have hsub : ((G.neighborFinset v).filter fun w => G.degree w ≤ d) ⊆ G.neighborFinset v \
      (G.neighborFinset v).filter fun z => z ≠ s ∧ G.degree z = G.maxDegree := by
    intro w hw
    simp only [mem_filter, mem_sdiff] at hw ⊢
    refine ⟨hw.1, fun h => ?_⟩
    have := h.2.2; omega
  have h1 := card_le_card hsub
  rw [card_sdiff_of_subset (filter_subset _ _), card_neighborFinset_eq_degree] at h1
  have h2 := G.degree_le_maxDegree v
  omega

/-- Every vertex with a neighbour has degree at least two (Apache `two_le_degree`, without
connectivity). -/
theorem two_le_degree' (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {s t : V} (hst : G.Adj s t) : 2 ≤ G.degree t := by
  have := degree_nbr_ge hG hcrit hst
  have h2 := G.degree_le_maxDegree s
  omega

/-- **K13** (Apache `fork_lemma`, stated without connectivity). -/
theorem fork_lemma' (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {a b u s₁ s₂ t₁ t₂ : V} (hd : Distinct7 a b u s₁ s₂ t₁ t₂)
    (hdeg : G.degree a + G.degree t₁ + G.degree t₂ + 1 ≤ G.maxDegree)
    (c : PEC G (Fin G.maxDegree)) (α β₁ β₂ γ₁ γ₂ : Fin G.maxDegree)
    (h : IsFork c a b u s₁ s₂ t₁ t₂ α β₁ β₂ γ₁ γ₂) : False :=
  no_fork hG hd (forkHyp_of_degree hG hdeg (two_le_degree' hG hcrit (c.col_adj h.cst₁))
    (two_le_degree' hG hcrit (c.col_adj h.cst₂)) hd.at₁ hd.bt₁ hd.at₂ hd.bt₂) c α β₁ β₂ γ₁ γ₂ h

/-- The colours present at `v ∉ {a, b}` are at most `d(v)`. -/
theorem card_present {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b) {v : V}
    (ha : v ≠ a) (hb : v ≠ b) : #(univ \ missing c v) ≤ G.degree v := by
  have h1 := card_missing_of_ne hcm ha hb
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

/-! ### Arms, the sets `L_A ∩ T`, and LW2 -/

/-- The edge `p q` has a colour in `A = φ̄(x) ∪ φ̄(y)`. -/
def InAcol (c : PEC G (Fin G.maxDegree)) (x y p q : V) : Prop :=
  ∃ β, c.col p q = some β ∧ InA c x y β

/-- An arm `(t, z)` at `u`: `z ∈ N_A`, `t ∈ L_A` small, `zt ∈ E` coloured in `A`. -/
structure Arm (c : PEC G (Fin G.maxDegree)) (x y u : V) (d : ℕ) (t z : V) : Prop where
  uz : G.Adj u z
  zy : z ≠ y
  zt : G.Adj z t
  small : G.degree t ≤ d
  ut : ¬ G.Adj u t
  tu : t ≠ u
  tx : t ≠ x
  cuz : InAcol c x y u z
  czt : InAcol c x y z t

/-- A valid colouring: hole `xy`, and `φ(yu)` missing at `x`. -/
def Valid (c : PEC G (Fin G.maxDegree)) (x y u : V) : Prop :=
  IsColMinus c x y ∧ ∃ α, c.col y u = some α ∧ c.IsFree x α

/-- A set of arms with distinct ends `t` (a partial choice function `t ↦ z_t`). -/
def GoodM (c : PEC G (Fin G.maxDegree)) (x y u : V) (d : ℕ) (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧ ∀ p ∈ M, Arm c x y u d p.1 p.2

theorem Valid.facts {c : PEC G (Fin G.maxDegree)} {x y u : V} (h : Valid c x y u) :
    u ≠ x ∧ u ≠ y ∧ G.Adj y u := by
  obtain ⟨hcm, α, hyu, -⟩ := h
  refine ⟨?_, ?_, c.col_adj hyu⟩
  · rintro rfl; rw [c.col_symm, hcm.uncol] at hyu; cases hyu
  · rintro rfl; rw [c.col_self] at hyu; cases hyu

/-- `|B| ≤ d - 2` where `B` is the complement of `A`. -/
theorem card_B (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {d : ℕ} (hx : G.degree x ≤ d) :
    #(univ \ (missing c x ∪ missing c y)) ≤ d - 2 := by
  have hdis : Disjoint (missing c x) (missing c y) := disjoint_left.2 fun θ h1 h2 =>
    hole_disjoint hG hcm (mem_missing.1 h1) (mem_missing.1 h2)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_union_of_disjoint hdis]
  have h1 := card_missing_left hcm
  have h2 := card_missing_right hcm
  have h3 := G.degree_le_maxDegree y
  omega

theorem inA_iff_mem {c : PEC G (Fin G.maxDegree)} {x y : V} {θ : Fin G.maxDegree} :
    InA c x y θ ↔ θ ∈ missing c x ∪ missing c y := by
  simp [InA, mem_missing]

/-! ### LW3: the improvement step -/

theorem Arm.mono {c c' : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} {t z : V}
    (h : Arm c x y u d t z) (h1 : InAcol c x y u z → InAcol c' x y u z)
    (h2 : InAcol c x y z t → InAcol c' x y z t) : Arm c' x y u d t z :=
  ⟨h.uz, h.zy, h.zt, h.small, h.ut, h.tu, h.tx, h1 h.cuz, h2 h.czt⟩

theorem Arm.ne_y {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} {t z : V}
    (h : Arm c x y u d t z) (hyu : G.Adj y u) : t ≠ y := by
  rintro rfl; exact h.ut hyu.symm

/-- An edge `zt` with `t ∉ {x, y}` is coloured. -/
theorem col_of_adj {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) {z t : V}
    (h : G.Adj z t) (htx : t ≠ x) (hty : t ≠ y) : ∃ θ, c.col z t = some θ := by
  have h' := hcm.total z t h (by
    intro he; rcases Sym2.eq_iff.1 he with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hty h1
    · exact htx h1)
  obtain ⟨θ, hθ⟩ := Option.ne_none_iff_exists'.1 h'
  exact ⟨θ, hθ⟩

/-- **LW3, improvement.** Swapping `P_{t₁}(δ, γ)` (with `γ ∈ B` on `z₁t₁`, `δ` missing at
`x` and `t₁`, `x ∉ P_{t₁}`, and `δ` avoiding the protected edges) adds the arm `(t₁, z₁)`. -/
theorem improve (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ}
    (hv : Valid c x y u) {M : Finset (V × V)} (hM : GoodM c x y u d M) {t₁ z₁ : V}
    (huz : G.Adj u z₁) (hzy : z₁ ≠ y) (hzt : G.Adj z₁ t₁)
    (hsmall : G.degree t₁ ≤ d) (hut : ¬ G.Adj u t₁) (htu : t₁ ≠ u) (htx : t₁ ≠ x)
    (hcuz : InAcol c x y u z₁) (htM : t₁ ∉ M.image Prod.fst)
    {γ δ : Fin G.maxDegree} (hγ : c.col z₁ t₁ = some γ) (hγA : ¬ InA c x y γ)
    (hδx : c.IsFree x δ) (hδt : c.IsFree t₁ δ) (hreach : ¬ (c.kempeGraph δ γ).Reachable x t₁)
    (hδyu : c.col y u ≠ some δ) (hδuz : c.col u z₁ ≠ some δ)
    (hδM : ∀ p ∈ M, c.col p.2 p.1 ≠ some δ ∧ c.col u p.2 ≠ some δ) :
    ∃ c' : PEC G (Fin G.maxDegree), Valid c' x y u ∧ GoodM c' x y u d (insert (t₁, z₁) M) := by
  obtain ⟨hcm, α, hyu, hα⟩ := hv
  set c' := c.kempeSwap δ γ t₁
  have hnr : ¬ (c.kempeGraph δ γ).Reachable t₁ x := fun h => hreach h.symm
  have hfx : ∀ ε, c'.IsFree x ε ↔ c.IsFree x ε := kfree_off c hnr
  have hfy : ∀ ε, c'.IsFree y ε ↔ c.IsFree y ε := isFree_kempeSwap_of_neither c δ γ t₁
    (fun h => hole_disjoint hG hcm hδx h) (fun h => hγA (Or.inr h))
  have hA' : ∀ ε, InA c' x y ε ↔ InA c x y ε := fun ε => by
    unfold InA; rw [hfx, hfy]
  have hkeep : ∀ p q, c.col p q ≠ some δ → InAcol c x y p q → InAcol c' x y p q := by
    rintro p q hne ⟨β, hβ, hβA⟩
    refine ⟨β, kcol_keep c hβ (Or.inl ⟨fun h => hne (h ▸ hβ), fun h => hγA (h ▸ hβA)⟩),
      (hA' β).2 hβA⟩
  have hδA : InA c x y δ := Or.inl hδx
  have hαγ : α ≠ γ := fun h => hγA (h ▸ Or.inl hα)
  have hαδ : α ≠ δ := fun h => hδyu (h ▸ hyu)
  refine ⟨c', ⟨hcm.kempeSwap δ γ t₁, α, kcol_keep c hyu (Or.inl ⟨hαδ, hαγ⟩), (hfx α).2 hα⟩,
    fun p hp q hq hpq => ?_, fun p hp => ?_⟩
  · rw [mem_insert] at hp hq
    have hfst : ∀ r ∈ M, r.1 ≠ t₁ := fun r hr he => htM (mem_image.2 ⟨r, hr, he⟩)
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exact absurd hpq.symm (hfst q hq)
    · exact absurd hpq (hfst p hp)
    · exact hM.1 p hp q hq hpq
  · rw [mem_insert] at hp
    rcases hp with rfl | hp
    · have h1 : c'.col t₁ z₁ = some δ := kcol_flip₂ c (by rw [c.col_symm]; exact hγ)
        (Reachable.refl t₁)
      exact ⟨huz, hzy, hzt, hsmall, hut, htu, htx, hkeep u z₁ hδuz hcuz,
        ⟨δ, by rw [c'.col_symm]; exact h1, (hA' δ).2 hδA⟩⟩
    · exact (hM.2 p hp).mono (hkeep _ _ (hδM p hp).2) (hkeep _ _ (hδM p hp).1)

/-! ### LW4: a fork -/

theorem Arm.z_ne_x (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hΔ : 2 * d ≤ G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y u : V} {t z : V}
    (h : Arm c x y u d t z) (hx : G.degree x ≤ d) : z ≠ x := by
  rintro rfl
  have := nbr_not_small hG hcrit hΔ h.zt hx
  have := h.small
  omega

/-- The seven fork vertices are distinct. -/
theorem distinct_of_arms {c c' : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} {t z t' z' : V}
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hyu : G.Adj y u)
    (h : Arm c x y u d t z) (h' : Arm c' x y u d t' z') (hzx : z ≠ x) (hzx' : z' ≠ x)
    (htt : t ≠ t') (hzz : z ≠ z') : Distinct7 x y u z z' t t' :=
  ⟨hxy, hux.symm, hzx.symm, hzx'.symm, h.tx.symm, h'.tx.symm, huy.symm, h.zy.symm, h'.zy.symm,
    (h.ne_y hyu).symm, (h'.ne_y hyu).symm, h.uz.ne, h'.uz.ne, h.tu.symm, h'.tu.symm, hzz,
    h.zt.ne, fun he => h'.ut (he ▸ h.uz), fun he => h.ut (he ▸ h'.uz), h'.zt.ne, htt⟩

/-- If `θ, η ∈ A`, the transposition `(θ η)` preserves membership in `A`. -/
theorem inA_swap_iff {c : PEC G (Fin G.maxDegree)} {x y : V} {θ η : Fin G.maxDegree}
    (hθ : InA c x y θ) (hη : InA c x y η) (ε : Fin G.maxDegree) :
    InA c x y (Equiv.swap θ η ε) ↔ InA c x y ε := by
  by_cases h1 : ε = θ
  · subst h1; rw [Equiv.swap_apply_left]; exact ⟨fun _ => hθ, fun _ => hη⟩
  by_cases h2 : ε = η
  · subst h2; rw [Equiv.swap_apply_right]; exact ⟨fun _ => hη, fun _ => hθ⟩
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Under the complementary switch from `w` (`w ∉ {x, y}` missing `θ` or `η`, both in `A`),
the hole ends see the transposed colours. -/
theorem compl_free_xy (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {θ η : Fin G.maxDegree} (hθ : InA c x y θ) (hη : InA c x y η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwx : w ≠ x) (hwy : w ≠ y) {z : V}
    (hz : z = x ∨ z = y) (ε : Fin G.maxDegree) :
    (kempeSwapCompl c θ η w).IsFree z ε ↔ c.IsFree z (Equiv.swap θ η ε) := by
  by_cases hr : (c.kempeGraph θ η).Reachable w z
  · rw [kempeSwapCompl_isFree_of_reachable c θ η hr]
    rcases chain_avoids_ab hG hcm hθ hη hw hwx hwy hz with h | ⟨h1, h2⟩
    · exact absurd hr h
    by_cases e1 : ε = θ
    · subst e1; rw [Equiv.swap_apply_left]; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    by_cases e2 : ε = η
    · subst e2; rw [Equiv.swap_apply_right]; exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩
    rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
  · exact kempeSwapCompl_isFree_of_not_reachable c θ η hr ε

theorem inA_compl (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {θ η : Fin G.maxDegree} (hθ : InA c x y θ) (hη : InA c x y η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwx : w ≠ x) (hwy : w ≠ y) (ε : Fin G.maxDegree) :
    InA (kempeSwapCompl c θ η w) x y ε ↔ InA c x y ε := by
  unfold InA
  rw [compl_free_xy hG hcm hθ hη hw hwx hwy (Or.inl rfl),
    compl_free_xy hG hcm hθ hη hw hwx hwy (Or.inr rfl)]
  exact inA_swap_iff hθ hη ε

theorem compl_inAcol (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {θ η : Fin G.maxDegree} (hθ : InA c x y θ) (hη : InA c x y η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwx : w ≠ x) (hwy : w ≠ y) {p q : V}
    (h : InAcol c x y p q) : InAcol (kempeSwapCompl c θ η w) x y p q := by
  obtain ⟨β, hβ, hβA⟩ := h
  by_cases hr : (c.kempeGraph θ η).Reachable w p
  · exact ⟨β, by rw [kempeSwapCompl_col_of_reachable c θ η hr, hβ],
      (inA_compl hG hcm hθ hη hw hwx hwy β).2 hβA⟩
  · refine ⟨Equiv.swap θ η β, by rw [kempeSwapCompl_col_of_not_reachable c θ η hr, hβ]; rfl, ?_⟩
    rw [inA_compl hG hcm hθ hη hw hwx hwy, inA_swap_iff hθ hη]; exact hβA

theorem swap_inAcol (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) {θ η : Fin G.maxDegree} (hθ : InA c x y θ) (hη : InA c x y η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwx : w ≠ x) (hwy : w ≠ y) {p q : V}
    (h : InAcol c x y p q) : InAcol (c.kempeSwap θ η w) x y p q := by
  obtain ⟨β, hβ, hβA⟩ := h
  have hk := inA_kempeSwap_keeps hG hcm hθ hη hw hwx hwy
  rcases kempeSwap_col_cases c θ η w p q with h1 | h1
  · exact ⟨β, by rw [h1, hβ], (hk β).2 hβA⟩
  · refine ⟨Equiv.swap θ η β, by rw [h1, hβ]; rfl, ?_⟩
    rw [hk, inA_swap_iff hθ hη]; exact hβA

/-- **LW4, second switch.** With `γ₂ = φ(zt)` present at `t₁` and `δ'` missing at `x, t₁, t`,
`t ∉ P_{t₁}(γ₂, δ')`, swapping `P_t(γ₂, δ')` gives a fork on `(z₁, t₁), (z, t)`. -/
theorem lw4_swap (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y u : V}
    (hcm : IsColMinus c x y) {α : Fin G.maxDegree} (hyu : c.col y u = some α)
    (hα : c.IsFree x α) {d : ℕ} {t₁ z₁ t z : V} (h1 : Arm c x y u d t₁ z₁) (h : Arm c x y u d t z)
    (hty : t ≠ y) {γ₁ γ₂ δ : Fin G.maxDegree} (hγ₁ : c.col z₁ t₁ = some γ₁)
    (hγ₁A : InA c x y γ₁) (hγ₂ : c.col z t = some γ₂) (hγ₂A : InA c x y γ₂)
    (hγ₁t : c.IsFree t γ₁) (hγ12 : γ₁ ≠ γ₂) (hδx : c.IsFree x δ) (hδα : δ ≠ α)
    (hδt₁ : c.IsFree t₁ δ) (hδt : c.IsFree t δ) (hnr : ¬ (c.kempeGraph γ₂ δ).Reachable t t₁) :
    ∃ (c'' : PEC G (Fin G.maxDegree)) (α'' β₁ β₂ : Fin G.maxDegree),
      IsFork c'' x y u z₁ z t₁ t α'' β₁ β₂ γ₁ δ := by
  set c'' := c.kempeSwap γ₂ δ t
  have hδA : InA c x y δ := Or.inl hδx
  have hw : c.IsFree t γ₂ ∨ c.IsFree t δ := Or.inr hδt
  have hkx := kempeSwap_keeps_ab hG hcm hγ₂A hδA hw h.tx hty (Or.inl rfl)
  have hk := inA_kempeSwap_keeps hG hcm hγ₂A hδA hw h.tx hty
  have hγ₁δ : γ₁ ≠ δ := by rintro rfl; exact hδt₁ z₁ (by rw [c.col_symm]; exact hγ₁)
  -- `y u`
  have hyu'' : ∃ α'', c''.col y u = some α'' ∧ c''.IsFree x α'' := by
    rcases kempeSwap_col_cases c γ₂ δ t y u with e | e
    · exact ⟨α, by rw [e, hyu], (hkx α).2 hα⟩
    · refine ⟨Equiv.swap γ₂ δ α, by rw [e, hyu]; rfl, (hkx _).2 ?_⟩
      by_cases e2 : α = γ₂
      · rw [e2, Equiv.swap_apply_left]; exact hδx
      · rw [Equiv.swap_apply_of_ne_of_ne e2 (Ne.symm hδα)]; exact hα
  obtain ⟨α'', hyu'', hα''⟩ := hyu''
  obtain ⟨β₁, hβ₁, hβ₁A⟩ := swap_inAcol hG hcm hγ₂A hδA hw h.tx hty h1.cuz
  obtain ⟨β₂, hβ₂, hβ₂A⟩ := swap_inAcol hG hcm hγ₂A hδA hw h.tx hty h.cuz
  have hnr' : ¬ (c.kempeGraph γ₂ δ).Reachable t t₁ := hnr
  refine ⟨c'', α'', β₁, β₂, ⟨hcm.kempeSwap γ₂ δ t, hyu'', hβ₁, hβ₂, ?_, ?_, hα'', hβ₁A, hβ₂A,
    (hk γ₁).2 hγ₁A, (hk δ).2 hδA, ?_, ?_⟩⟩
  · rw [c''.col_symm]
    exact kcol_keep c (by rw [c.col_symm]; exact hγ₁) (Or.inr hnr)
  · rw [c''.col_symm]
    exact kcol_flip₁ c (by rw [c.col_symm]; exact hγ₂) (Reachable.refl t)
  · exact (kfree_of_ne c hγ12 hγ₁δ).2 hγ₁t
  · exact (kfree_off c hnr δ).2 hδt₁

/-- **LW4, core** (refactored for the fourth-power LOW): a valid
colouring with `d + 2` arms with distinct ends and distinct middle vertices, and a colour `δ ≠ α`
missing at `x` and at all ends, gives a fork, which the fork lemma forbids. Only `Δ ≥ 4d + 1` is
needed (for the second common colour `δ'`). -/
theorem lw4_core (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hd : 2 ≤ d) (hΔ : 4 * d + 1 ≤ G.maxDegree) {x y u : V}
    (hx : G.degree x ≤ d) {c : PEC G (Fin G.maxDegree)} (hcm : IsColMinus c x y)
    {α : Fin G.maxDegree} (hyu : c.col y u = some α) (hα : c.IsFree x α)
    {P : Finset (V × V)} (hP : GoodM c x y u d P) (hPs : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q)
    (hcard : #P = d + 2) {δ : Fin G.maxDegree} (hδx : c.IsFree x δ) (hδα : δ ≠ α)
    (hδt : ∀ p ∈ P, c.IsFree p.1 δ) : False := by
  classical
  have hd2 : 2 * d ≤ G.maxDegree := by omega
  obtain ⟨hux, huy, hyu'⟩ := (show Valid c x y u from ⟨hcm, α, hyu, hα⟩).facts
  have hxy : x ≠ y := hcm.adj.ne
  have hfork : ∀ (c' : PEC G (Fin G.maxDegree)) (p q : V × V), p ∈ P → q ∈ P → p ≠ q →
      ∀ α' β₁ β₂ γ₁ γ₂, IsFork c' x y u p.2 q.2 p.1 q.1 α' β₁ β₂ γ₁ γ₂ → False := by
    intro c' p q hp hq hpq α' β₁ β₂ γ₁ γ₂ hF
    have ha := hP.2 p hp
    have hb := hP.2 q hq
    have htt : p.1 ≠ q.1 := fun h => hpq (hP.1 p hp q hq h)
    have hzz : p.2 ≠ q.2 := fun h => hpq (hPs p hp q hq h)
    refine fork_lemma' hG hcrit (distinct_of_arms hxy hux huy hyu' ha hb
      (ha.z_ne_x hG hcrit hd2 hx) (hb.z_ne_x hG hcrit hd2 hx) htt hzz) ?_ c' _ _ _ _ _ hF
    have := ha.small
    have := hb.small
    nlinarith
  obtain ⟨p₀, hp₀⟩ : P.Nonempty := card_pos.1 (by omega)
  have a₀ := hP.2 p₀ hp₀
  obtain ⟨γ₁, hγ₁, hγ₁A⟩ := a₀.czt
  have hγδ : γ₁ ≠ δ := by
    rintro rfl; exact hδt p₀ hp₀ p₀.2 (by rw [c.col_symm]; exact hγ₁)
  -- the complementary switch
  set c' := kempeSwapCompl c γ₁ δ p₀.1
  have hδA : InA c x y δ := Or.inl hδx
  have hw : c.IsFree p₀.1 γ₁ ∨ c.IsFree p₀.1 δ := Or.inr (hδt p₀ hp₀)
  have ht1y := a₀.ne_y hyu'
  have hcm' : IsColMinus c' x y := hcm.kempeSwapCompl γ₁ δ p₀.1
  have hfx := compl_free_xy hG hcm hγ₁A hδA hw a₀.tx ht1y (Or.inl rfl)
  have hA' := inA_compl hG hcm hγ₁A hδA hw a₀.tx ht1y
  obtain ⟨α', hyu₁, hα'⟩ : ∃ α', c'.col y u = some α' ∧ c'.IsFree x α' := by
    by_cases hr : (c.kempeGraph γ₁ δ).Reachable p₀.1 y
    · refine ⟨α, by rw [kempeSwapCompl_col_of_reachable c γ₁ δ hr, hyu], (hfx α).2 ?_⟩
      by_cases e : α = γ₁
      · rw [e, Equiv.swap_apply_left]; exact hδx
      · rw [Equiv.swap_apply_of_ne_of_ne e (fun h => hδα h.symm)]; exact hα
    · refine ⟨Equiv.swap γ₁ δ α, by rw [kempeSwapCompl_col_of_not_reachable c γ₁ δ hr, hyu]; rfl,
        (hfx _).2 ?_⟩
      rw [Equiv.swap_apply_self]; exact hα
  have harm : ∀ p ∈ P, Arm c' x y u d p.1 p.2 := fun p hp =>
    (hP.2 p hp).mono (compl_inAcol hG hcm hγ₁A hδA hw a₀.tx ht1y)
      (compl_inAcol hG hcm hγ₁A hδA hw a₀.tx ht1y)
  have hγ₁' : c'.col p₀.2 p₀.1 = some γ₁ := by
    rw [c'.col_symm, kempeSwapCompl_col_of_reachable c γ₁ δ (Reachable.refl _), c.col_symm, hγ₁]
  have hγ₁A' : InA c' x y γ₁ := (hA' γ₁).2 hγ₁A
  -- the ends off `P_{t₁}(γ₁, δ)`
  set I := (P.erase p₀).filter fun p => ¬ (c.kempeGraph γ₁ δ).Reachable p₀.1 p.1
  have hIP : ∀ p ∈ I, p ∈ P ∧ p ≠ p₀ ∧ ¬ (c.kempeGraph γ₁ δ).Reachable p₀.1 p.1 := by
    intro p hp
    simp only [I, mem_filter, mem_erase] at hp
    exact ⟨hp.1.2, hp.1.1, hp.2⟩
  have hI : d ≤ #I := by
    have h1 : #((P.erase p₀).filter fun p => (c.kempeGraph γ₁ δ).Reachable p₀.1 p.1) + #I =
        #(P.erase p₀) := card_filter_add_card_filter_not _
    have h2 : #((P.erase p₀).filter fun p => (c.kempeGraph γ₁ δ).Reachable p₀.1 p.1) ≤ 1 := by
      refine card_le_one.2 fun p hp q hq => ?_
      by_contra hpq
      simp only [mem_filter, mem_erase] at hp hq
      have hne : ∀ r ∈ P, r ≠ p₀ → p₀.1 ≠ r.1 := fun r hr hr0 h => hr0 (hP.1 r hr p₀ hp₀ h.symm)
      exact not_three_linked c (α := γ₁) (β := δ) (hne p hp.1.2 hp.1.1) (hne q hq.1.2 hq.1.1)
        (fun h => hpq (hP.1 p hp.1.2 q hq.1.2 h)) (Or.inr (hδt p₀ hp₀)) (Or.inr (hδt p hp.1.2))
        (Or.inr (hδt q hq.1.2)) hp.2 hq.2
    have h3 := card_erase_of_mem hp₀
    omega
  have hfree1 : ∀ p ∈ I, c'.IsFree p.1 γ₁ := fun p hp =>
    kempeSwapCompl_isFree_swap c (hIP p hp).2.2 (hδt p (hIP p hp).1)
  have hγne : ∀ p ∈ I, ∀ γ, c'.col p.2 p.1 = some γ → γ ≠ γ₁ := by
    rintro p hp γ hγ rfl
    exact hfree1 p hp p.2 (by rw [c'.col_symm]; exact hγ)
  by_cases hA : ∃ p ∈ I, ∃ γ, c'.col p.2 p.1 = some γ ∧ c'.IsFree p₀.1 γ
  · obtain ⟨p, hpI, γ, hγ, hγf⟩ := hA
    obtain ⟨hp, hp0, -⟩ := hIP p hpI
    obtain ⟨β₁, hβ₁, hβ₁A⟩ := (harm p₀ hp₀).cuz
    obtain ⟨β₂, hβ₂, hβ₂A⟩ := (harm p hp).cuz
    obtain ⟨γ', hγ', hγA⟩ := (harm p hp).czt
    rw [hγ] at hγ'
    cases hγ'
    exact hfork c' p₀ p hp₀ hp (Ne.symm hp0) α' β₁ β₂ γ₁ γ
      ⟨hcm', hyu₁, hβ₁, hβ₂, hγ₁', hγ, hα', hβ₁A, hβ₂A, hγ₁A', hγA, hfree1 p hpI, hγf⟩
  push Not at hA
  have hwe : ∀ p ∈ I, ∃ w γ, c'.col p.2 p.1 = some γ ∧ InA c' x y γ ∧
      c'.col p₀.1 w = some γ := by
    intro p hp
    obtain ⟨γ, hγ, hγA⟩ := (harm p (hIP p hp).1).czt
    have := hA p hp γ hγ
    unfold IsFree at this
    push Not at this
    obtain ⟨w, hw⟩ := this
    exact ⟨w, γ, hγ, hγA, hw⟩
  have : Nonempty V := ⟨x⟩
  have : Nonempty (Fin G.maxDegree) := ⟨α⟩
  choose! wf γf hwf using hwe
  obtain ⟨p, hp, q, hq, hpq, hwpq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := I) (t := (G.neighborFinset p₀.1).erase p₀.2) (f := wf) (by
      rw [card_erase_of_mem (by rw [mem_neighborFinset]; exact a₀.zt.symm),
        card_neighborFinset_eq_degree]
      have := a₀.small
      omega) (fun r hr => by
      obtain ⟨h1, -, h3⟩ := hwf r hr
      simp only [mem_coe, mem_erase, mem_neighborFinset]
      refine ⟨fun he => ?_, c'.col_adj h3⟩
      rw [he, c'.col_symm, hγ₁'] at h3
      exact hγne r hr _ h1 (Option.some_injective _ h3).symm)
  have hγpq : γf p = γf q := by
    have h1 := (hwf p hp).2.2
    have h2 := (hwf q hq).2.2
    rw [hwpq, h2] at h1
    exact (Option.some_injective _ h1).symm
  -- `δ'` missing at `x, t₁, t_p, t_q`
  obtain ⟨hpP, hp0, -⟩ := hIP p hp
  obtain ⟨hqP, hq0, -⟩ := hIP q hq
  have hpres' : ∀ r ∈ P, #(univ \ missing c' r.1) ≤ d := fun r hr =>
    (card_present hcm' (hP.2 r hr).tx ((hP.2 r hr).ne_y hyu')).trans (hP.2 r hr).small
  obtain ⟨δ', hδx', hδn'⟩ := exists_mem_notMem_of_card_lt_card
    (s := insert α' ((univ \ missing c' p₀.1) ∪ (univ \ missing c' p.1) ∪
      (univ \ missing c' q.1))) (t := missing c' x) (by
      have h1 := card_insert_le α' ((univ \ missing c' p₀.1) ∪ (univ \ missing c' p.1) ∪
        (univ \ missing c' q.1))
      have h2 := card_union_le ((univ \ missing c' p₀.1) ∪ (univ \ missing c' p.1))
        (univ \ missing c' q.1)
      have h3 := card_union_le (univ \ missing c' p₀.1) (univ \ missing c' p.1)
      have h4 := card_missing_left hcm'
      have := hpres' p₀ hp₀
      have := hpres' p hpP
      have := hpres' q hqP
      nlinarith)
  simp only [mem_insert, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at hδn'
  obtain ⟨hδα', ⟨hδ0, hδp⟩, hδq⟩ := hδn'
  rw [mem_missing] at hδx' hδ0 hδp hδq
  have finish : ∀ r ∈ I, c'.IsFree r.1 δ' →
      ¬ (c'.kempeGraph (γf r) δ').Reachable r.1 p₀.1 → False := by
    intro r hr hδr hnr
    obtain ⟨hrP, hr0, -⟩ := hIP r hr
    obtain ⟨h1, h2, -⟩ := hwf r hr
    obtain ⟨c'', α'', β₁, β₂, hF⟩ := lw4_swap hG hcm' hyu₁ hα' (harm p₀ hp₀) (harm r hrP)
      ((hP.2 r hrP).ne_y hyu') hγ₁' hγ₁A' h1 h2 (hfree1 r hr) (Ne.symm (hγne r hr _ h1))
      hδx' hδα' hδ0 hδr hnr
    exact hfork c'' p₀ r hp₀ hrP (Ne.symm hr0) α'' β₁ β₂ γ₁ δ' hF
  have hne : ∀ r ∈ P, r ≠ p₀ → p₀.1 ≠ r.1 := fun r hr hr0 h => hr0 (hP.1 r hr p₀ hp₀ h.symm)
  by_cases hrp : (c'.kempeGraph (γf p) δ').Reachable p.1 p₀.1
  · refine finish q hq hδq fun hrq => ?_
    rw [← hγpq] at hrq
    exact not_three_linked c' (α := γf p) (β := δ') (hne p hpP hp0) (hne q hqP hq0)
      (fun h => hpq (hP.1 p hpP q hqP h)) (Or.inr hδ0) (Or.inr hδp) (Or.inr hδq) hrp.symm
      hrq.symm
  · exact finish p hp hδp hrp

/-! ### LOW(d) -/

end Caochen
