/-
Fourth-power Cao-Chen, part 3: LOW with arm matchings.

Part of the Cao-Chen formalisation of this project (bespoke code, Apache-2.0 compatible).
-/
import OverfullExplicit.CaoChen.QPay

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# LOW by counting (start, middle) pairs

* `GoodM2`: a *matching* of arms (distinct ends `t` and distinct middle vertices `z`);
  `improve2` (`improve` with `z₁ ∉ M.snd`) and `exists_max_arms2`;
* `avg_delta`: a matching of `2d + 4` arms has `d + 2` ends sharing a colour `δ ≠ α` missing at
  `x` (averaging), which feeds `lw4_core`;
* `endpoint_bound`: at an endpoint `u = y_α` witnessed by `x` with `d(x) ≤ d`, the pairs
  `(t, z)` with `d(t) ≤ d`, `t ≠ u`, `z ∈ N(u) ∩ N(t)` number at most `6d² + 3d`;
* `trip_bound`: `Σ_{d(t) ≤ D} d(t) (Δ + 1 - d(t)) ≤ (6D² + 3D) n` ((start, middle) pairs);
* `low_count`: `#{t : d(t) ≤ D} (Δ + 1 - D) ≤ 24 D n` (halving recursion in place of dyadic bands).
-/

namespace Caochen.Q4

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull Caochen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Arm matchings -/

/-- A matching of arms: distinct ends and distinct middle vertices. -/
def GoodM2 (c : PEC G (Fin G.maxDegree)) (x y u : V) (d : ℕ) (M : Finset (V × V)) : Prop :=
  GoodM c x y u d M ∧ ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q

theorem GoodM2.mono {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} {M P : Finset (V × V)}
    (h : GoodM2 c x y u d M) (hP : P ⊆ M) : GoodM2 c x y u d P :=
  ⟨⟨fun p hp q hq => h.1.1 p (hP hp) q (hP hq), fun p hp => h.1.2 p (hP hp)⟩,
    fun p hp q hq => h.2 p (hP hp) q (hP hq)⟩

/-- **`improve` for matchings**: the new arm `(t₁, z₁)` also needs `z₁ ∉ M.snd`. -/
theorem improve2 (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ}
    (hv : Valid c x y u) {M : Finset (V × V)} (hM : GoodM2 c x y u d M) {t₁ z₁ : V}
    (huz : G.Adj u z₁) (hzy : z₁ ≠ y) (hzt : G.Adj z₁ t₁)
    (hsmall : G.degree t₁ ≤ d) (hut : ¬ G.Adj u t₁) (htu : t₁ ≠ u) (htx : t₁ ≠ x)
    (hcuz : InAcol c x y u z₁) (htM : t₁ ∉ M.image Prod.fst) (hzM : z₁ ∉ M.image Prod.snd)
    {γ δ : Fin G.maxDegree} (hγ : c.col z₁ t₁ = some γ) (hγA : ¬ InA c x y γ)
    (hδx : c.IsFree x δ) (hδt : c.IsFree t₁ δ) (hreach : ¬ (c.kempeGraph δ γ).Reachable x t₁)
    (hδyu : c.col y u ≠ some δ) (hδuz : c.col u z₁ ≠ some δ)
    (hδM : ∀ p ∈ M, c.col p.2 p.1 ≠ some δ ∧ c.col u p.2 ≠ some δ) :
    ∃ c' : PEC G (Fin G.maxDegree), Valid c' x y u ∧ GoodM2 c' x y u d (insert (t₁, z₁) M) := by
  obtain ⟨c', hv', hM'⟩ := improve hG hv hM.1 huz hzy hzt hsmall hut htu htx hcuz htM hγ hγA
    hδx hδt hreach hδyu hδuz hδM
  refine ⟨c', hv', hM', fun p hp q hq hpq => ?_⟩
  have hsnd : ∀ r ∈ M, r.2 ≠ z₁ := fun r hr he => hzM (mem_image.2 ⟨r, hr, he⟩)
  rw [mem_insert] at hp hq
  rcases hp with rfl | hp <;> rcases hq with rfl | hq
  · rfl
  · exact absurd hpq.symm (hsnd q hq)
  · exact absurd hpq (hsnd p hp)
  · exact hM.2 p hp q hq hpq

/-- A maximal arm matching. -/
theorem exists_max_arms2 {c₀ : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ}
    (hv₀ : Valid c₀ x y u) : ∃ (c : PEC G (Fin G.maxDegree)) (M : Finset (V × V)),
      Valid c x y u ∧ GoodM2 c x y u d M ∧ ∀ (c' : PEC G (Fin G.maxDegree)) (M' : Finset (V × V)),
        Valid c' x y u → GoodM2 c' x y u d M' → #M' ≤ #M := by
  classical
  let P : ℕ → Prop := fun n => ∃ (c : PEC G (Fin G.maxDegree)) (M : Finset (V × V)),
    Valid c x y u ∧ GoodM2 c x y u d M ∧ #M = n
  have hP0 : P 0 := ⟨c₀, ∅, hv₀, ⟨⟨by simp, by simp⟩, by simp⟩, rfl⟩
  have hPb : ∀ n, P n → n ≤ Fintype.card (V × V) := by
    rintro n ⟨c, M, -, -, rfl⟩; exact card_le_univ M
  obtain ⟨c, M, hv, hM, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨c, M, hv, hM, fun c' M' hv' hM' => ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (hPb _ ⟨c', M', hv', hM', rfl⟩) ⟨c', M', hv', hM', rfl⟩

/-! ### Averaging: a common colour at `d + 2` ends -/

/-- **Averaging.** A matching `M` of at least `2d + 4` arms (with `d(x) ≤ d`, `Δ ≥ 4d`) contains
`d + 2` arms whose ends all miss a common colour `δ ≠ α` that is missing at `x`. -/
theorem avg_delta {c : PEC G (Fin G.maxDegree)} {x y u : V} {d : ℕ} (hd : 1 ≤ d)
    (hcm : IsColMinus c x y) (hyu' : G.Adj y u) (α : Fin G.maxDegree)
    (hx : G.degree x ≤ d) (hΔ : 4 * d ≤ G.maxDegree) {M : Finset (V × V)}
    (hM : GoodM c x y u d M) (hcard : 2 * d + 4 ≤ #M) :
    ∃ δ, c.IsFree x δ ∧ δ ≠ α ∧ ∃ P ⊆ M, #P = d + 2 ∧ ∀ p ∈ P, c.IsFree p.1 δ := by
  classical
  set X := (missing c x).erase α
  have hX : G.maxDegree - d ≤ #X := by
    have h1 := card_missing_left hcm
    have h2 := pred_card_le_card_erase (s := missing c x) (a := α)
    simp only [X]; omega
  have hXΔ : #X ≤ G.maxDegree := (card_le_univ _).trans (by simp)
  have hrow : ∀ p ∈ M, #X - d ≤ #(X.filter fun δ => c.IsFree p.1 δ) := by
    intro p hp
    have hpres := (card_present hcm (hM.2 p hp).tx ((hM.2 p hp).ne_y hyu')).trans (hM.2 p hp).small
    have hsub : X ⊆ X.filter (fun δ => c.IsFree p.1 δ) ∪ (univ \ missing c p.1) := by
      intro δ hδ
      by_cases h : c.IsFree p.1 δ
      · exact mem_union_left _ (mem_filter.2 ⟨hδ, h⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, fun h' => h (mem_missing.1 h')⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  by_contra hcon
  have hcol : ∀ δ ∈ X, #(M.filter fun p => c.IsFree p.1 δ) ≤ d + 1 := by
    intro δ hδ
    by_contra h
    push Not at h
    obtain ⟨P, hPM, hPc⟩ := exists_subset_card_eq (show d + 2 ≤ #(M.filter fun p => c.IsFree p.1 δ) by omega)
    have hδX := mem_erase.1 hδ
    exact hcon ⟨δ, mem_missing.1 hδX.2, hδX.1, P, hPM.trans (filter_subset _ _), hPc,
      fun p hp => (mem_filter.1 (hPM hp)).2⟩
  have hsum : ∑ p ∈ M, #(X.filter fun δ => c.IsFree p.1 δ) =
      ∑ δ ∈ X, #(M.filter fun p => c.IsFree p.1 δ) := by
    simp only [card_filter]; exact Finset.sum_comm
  have h1 : #M * (#X - d) ≤ ∑ p ∈ M, #(X.filter fun δ => c.IsFree p.1 δ) := by
    calc #M * (#X - d) = ∑ _p ∈ M, (#X - d) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hrow
  have h2 : ∑ δ ∈ X, #(M.filter fun p => c.IsFree p.1 δ) ≤ #X * (d + 1) := by
    calc _ ≤ ∑ _δ ∈ X, (d + 1) := sum_le_sum hcol
      _ = #X * (d + 1) := by rw [sum_const, smul_eq_mul]
  obtain ⟨w, hw⟩ : ∃ w, #X = w + d := ⟨#X - d, by omega⟩
  have hw2 : 2 * d ≤ w := by omega
  rw [hw, Nat.add_sub_cancel] at h1
  rw [hw] at h2
  have h3 : (2 * d + 4) * w ≤ #M * w := Nat.mul_le_mul_right _ hcard
  nlinarith

/-! ### The endpoint bound -/

/-- The small neighbours of `v`. -/
noncomputable def smallN (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w => G.degree w ≤ d

/-- The paths `t - z - u` ending at `u` with `d(t) ≤ d`: pairs `(t, z)`. -/
noncomputable def Pset (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (u : V) : Finset (V × V) :=
  univ.filter fun p => G.degree p.1 ≤ d ∧ p.1 ≠ u ∧ G.Adj u p.2 ∧ G.Adj p.2 p.1

theorem mem_Pset {d : ℕ} {u : V} {p : V × V} :
    p ∈ Pset G d u ↔ G.degree p.1 ≤ d ∧ p.1 ≠ u ∧ G.Adj u p.2 ∧ G.Adj p.2 p.1 := by
  simp [Pset]

theorem ep_arith (m M : ℕ) (hM : M ≤ 2 * (m + 2) + 3) :
    (m + 1) + m * (m + 1) + (m + 1) * (m + 2) + (m + 2) + M * (m + 1) + M * (m + 2) + m ≤
      6 * (m + 2) ^ 2 + 3 * (m + 2) := by
  nlinarith

/-- **The endpoint bound.** At `u = y_α` (a valid colouring of `G - xy` with `d(x) ≤ d`), the
pairs `(t, z)` with `d(t) ≤ d`, `t ≠ u` and `z ∈ N(u) ∩ N(t)` number at most `6d² + 3d`
(`Δ ≥ 7d + 9`). A maximum arm matching of `2d + 4` arms gives a fork (`avg_delta`, `lw4_core`);
otherwise the pairs are covered by `z = y`, `z ∈ N_B`, `t ∈ N(u)`, `t = x`, matched `z`, matched
`t`, and at most `|B|` remaining pairs (two remaining pairs with the same `B`-colour would allow
`improve2`). -/
theorem endpoint_bound (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {d : ℕ} (hd : 2 ≤ d) (hΔ : 7 * d + 9 ≤ G.maxDegree) {c₀ : PEC G (Fin G.maxDegree)}
    {x y u : V} (hv₀ : Valid c₀ x y u) (hx : G.degree x ≤ d) :
    #(Pset G d u) ≤ 6 * d ^ 2 + 3 * d := by
  classical
  obtain ⟨c, M, hv, hM, hmax⟩ := exists_max_arms2 (d := d) hv₀
  have hd2 : 2 * d ≤ G.maxDegree := by omega
  obtain ⟨hux, huy, hyu'⟩ := hv.facts
  obtain ⟨hcm, α, hyu, hα⟩ := hv
  have hv : Valid c x y u := ⟨hcm, α, hyu, hα⟩
  -- a large matching gives a fork
  have hMle : #M ≤ 2 * d + 3 := by
    by_contra h
    push Not at h
    obtain ⟨δ, hδx, hδα, P, hPM, hPc, hPδ⟩ :=
      avg_delta (by omega) hcm hyu' α hx (by omega) hM.1 (by omega)
    have hP := hM.mono hPM
    exact lw4_core hG hcrit hd (by omega) hx hcm hyu hα hP.1 hP.2 hPc hδx hδα hPδ
  have hxy : x ≠ y := hcm.adj.ne
  have hy : d < G.degree y := nbr_not_small hG hcrit hd2 hcm.adj hx
  have hins : ∀ (c' : PEC G (Fin G.maxDegree)) t z, Valid c' x y u →
      t ∉ M.image Prod.fst → z ∉ M.image Prod.snd →
      GoodM2 c' x y u d (insert (t, z) M) → False := by
    intro c' t z hv' ht hz hM'
    have := hmax c' _ hv' hM'
    rw [card_insert_of_notMem fun h => ht (mem_image.2 ⟨_, h, rfl⟩)] at this
    omega
  have harm : ∀ t z, t ∉ M.image Prod.fst → z ∉ M.image Prod.snd → Arm c x y u d t z → False := by
    intro t z ht hz ha
    refine hins c t z hv ht hz ⟨⟨fun p hp q hq hpq => ?_, fun p hp => ?_⟩, fun p hp q hq hpq => ?_⟩
    · rw [mem_insert] at hp hq
      have hfst : ∀ r ∈ M, r.1 ≠ t := fun r hr he => ht (mem_image.2 ⟨r, hr, he⟩)
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · exact absurd hpq.symm (hfst q hq)
      · exact absurd hpq (hfst p hp)
      · exact hM.1.1 p hp q hq hpq
    · rw [mem_insert] at hp
      rcases hp with rfl | hp
      · exact ha
      · exact hM.1.2 p hp
    · rw [mem_insert] at hp hq
      have hsnd : ∀ r ∈ M, r.2 ≠ z := fun r hr he => hz (mem_image.2 ⟨r, hr, he⟩)
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · exact absurd hpq.symm (hsnd q hq)
      · exact absurd hpq (hsnd p hp)
      · exact hM.2 p hp q hq hpq
  set B := univ \ (missing c x ∪ missing c y) with hBdef
  have hB : #B ≤ d - 2 := card_B hG hcm hx
  have hsN : ∀ v, #(smallN G d v) ≤ d - 1 := fun v => card_small_nbrs hG hcrit (by omega) hd2 v
  -- the classes
  set NB := (G.neighborFinset u).filter fun z => z ≠ y ∧ ¬ InAcol c x y u z
  set C1 := (smallN G d y).image fun t => (t, y)
  set C2 := NB.biUnion fun z => (smallN G d z).image fun t => (t, z)
  set C3 := (smallN G d u).biUnion fun t => (G.neighborFinset t).image fun z => (t, z)
  set C4 := (G.neighborFinset x).image fun z => (x, z)
  set C5 := (M.image Prod.snd).biUnion fun z => (smallN G d z).image fun t => (t, z)
  set C6 := (M.image Prod.fst).biUnion fun t => (G.neighborFinset t).image fun z => (t, z)
  set Rem := (Pset G d u).filter fun p => p.2 ≠ y ∧ InAcol c x y u p.2 ∧ ¬ G.Adj u p.1 ∧
    p.1 ≠ x ∧ p.2 ∉ M.image Prod.snd ∧ p.1 ∉ M.image Prod.fst
  have hsub : Pset G d u ⊆ C1 ∪ C2 ∪ C3 ∪ C4 ∪ C5 ∪ C6 ∪ Rem := by
    intro p hp
    obtain ⟨hpd, hpu, hup, hpp⟩ := mem_Pset.1 hp
    simp only [mem_union]
    by_cases h1 : p.2 = y
    · left; left; left; left; left; left
      exact mem_image.2 ⟨p.1, by simp [smallN, h1 ▸ hpp, hpd], by rw [← h1]⟩
    by_cases h2 : InAcol c x y u p.2
    swap
    · left; left; left; left; left; right
      exact mem_biUnion.2 ⟨p.2, by simp [NB, hup, h1, h2], mem_image.2 ⟨p.1, by
        simp [smallN, hpp, hpd], rfl⟩⟩
    by_cases h3 : G.Adj u p.1
    · left; left; left; left; right
      exact mem_biUnion.2 ⟨p.1, by simp [smallN, h3, hpd], mem_image.2 ⟨p.2, by
        simp [hpp.symm], rfl⟩⟩
    by_cases h4 : p.1 = x
    · left; left; left; right
      exact mem_image.2 ⟨p.2, by simp [← h4, hpp.symm], by rw [← h4]⟩
    by_cases h5 : p.2 ∈ M.image Prod.snd
    · left; left; right
      exact mem_biUnion.2 ⟨p.2, h5, mem_image.2 ⟨p.1, by simp [smallN, hpp, hpd], rfl⟩⟩
    by_cases h6 : p.1 ∈ M.image Prod.fst
    · left; right
      exact mem_biUnion.2 ⟨p.1, h6, mem_image.2 ⟨p.2, by simp [hpp.symm], rfl⟩⟩
    · right
      exact mem_filter.2 ⟨hp, h1, h2, h3, h4, h5, h6⟩
  -- the class sizes
  have hC1 : #C1 ≤ d - 1 := card_image_le.trans (hsN y)
  have hcol : ∀ v, G.Adj u v → ∃ θ, c.col u v = some θ := by
    intro v huv
    have h := hcm.total u v huv (by
      intro he; rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp_all)
    obtain ⟨θ, hθ⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨θ, hθ⟩
  have hNB : #NB ≤ d - 2 := by
    have : #NB ≤ #(B.image some) := by
      refine card_le_card_of_injOn (fun v => c.col u v) (fun v hv => ?_) (fun v hv v' hv' he => ?_)
      · simp only [NB, coe_filter, Set.mem_ofPred_eq, mem_neighborFinset] at hv
        obtain ⟨θ, hθ⟩ := hcol v hv.1
        simp only [coe_image, Set.mem_image, mem_coe]
        refine ⟨θ, ?_, hθ.symm⟩
        rw [hBdef, mem_sdiff, ← inA_iff_mem]
        exact ⟨mem_univ _, fun h => hv.2.2 ⟨θ, hθ, h⟩⟩
      · simp only [NB, coe_filter, Set.mem_ofPred_eq, mem_neighborFinset] at hv hv'
        obtain ⟨θ, hθ⟩ := hcol v hv.1
        simp only at he
        rw [hθ] at he
        exact c.col_proper hθ he.symm
    have h2 := card_image_le (s := B) (f := some)
    omega
  have hC2 : #C2 ≤ (d - 2) * (d - 1) :=
    (card_biUnion_le_card_mul _ _ _ fun z _ => card_image_le.trans (hsN z)).trans
      (Nat.mul_le_mul_right _ hNB)
  have hC3 : #C3 ≤ (d - 1) * d := by
    refine (card_biUnion_le_card_mul _ _ _ fun t ht => card_image_le.trans ?_).trans
      (Nat.mul_le_mul_right _ (hsN u))
    rw [card_neighborFinset_eq_degree]; exact (mem_filter.1 ht).2
  have hC4 : #C4 ≤ d := card_image_le.trans (by rw [card_neighborFinset_eq_degree]; exact hx)
  have hC5 : #C5 ≤ #M * (d - 1) :=
    (card_biUnion_le_card_mul _ _ _ fun z _ => card_image_le.trans (hsN z)).trans
      (Nat.mul_le_mul_right _ card_image_le)
  have hC6 : #C6 ≤ #M * d := by
    refine (card_biUnion_le_card_mul _ _ _ fun t ht => card_image_le.trans ?_).trans
      (Nat.mul_le_mul_right _ card_image_le)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
    rw [card_neighborFinset_eq_degree]; exact (hM.1.2 p hp).small
  -- the remaining pairs inject into `B`
  have hRem1 : ∀ p ∈ Rem, ∃ γ, c.col p.2 p.1 = some γ ∧ ¬ InA c x y γ := by
    intro p hp
    obtain ⟨hpP, h1, h2, h3, h4, h5, h6⟩ := mem_filter.1 hp
    obtain ⟨hpd, hpu, hup, hpp⟩ := mem_Pset.1 hpP
    have hpy : p.1 ≠ y := by rintro he; exact h3 (he ▸ hyu'.symm)
    obtain ⟨γ, hγ⟩ := col_of_adj hcm hpp h4 hpy
    exact ⟨γ, hγ, fun hA => harm p.1 p.2 h6 h5 ⟨hup, h1, hpp, hpd, h3, hpu, h4, h2, γ, hγ, hA⟩⟩
  have hRem : #Rem ≤ d - 2 := by
    refine le_trans ?_ hB
    refine card_le_card_of_injOn (fun p => (c.col p.2 p.1).getD α) (fun p hp => ?_)
      (fun p hp p' hp' he => ?_)
    · obtain ⟨γ, hγ, hγA⟩ := hRem1 p hp
      simp only [hγ, Option.getD_some, mem_coe]
      rw [hBdef, mem_sdiff, ← inA_iff_mem]; exact ⟨mem_univ _, hγA⟩
    · by_contra hne
      have hp1 := hp; have hp1' := hp'
      simp only [Rem, coe_filter, Set.mem_ofPred_eq] at hp1 hp1'
      obtain ⟨hpP, h1, h2, h3, h4, h5, h6⟩ := hp1
      obtain ⟨hpP', h1', h2', h3', h4', h5', h6'⟩ := hp1'
      obtain ⟨hpd, hpu, hup, hpp⟩ := mem_Pset.1 hpP
      obtain ⟨hpd', hpu', hup', hpp'⟩ := mem_Pset.1 hpP'
      obtain ⟨γ, hγ, hγA⟩ := hRem1 p hp
      obtain ⟨γ', hγ', hγA'⟩ := hRem1 p' hp'
      simp only [hγ, hγ', Option.getD_some] at he
      subst he
      have htt : p.1 ≠ p'.1 := by
        intro h
        apply hne
        have : p.2 = p'.2 := c.col_proper (by rw [c.col_symm, h] at hγ; exact hγ)
          (by rw [c.col_symm] at hγ'; exact hγ')
        exact Prod.ext h this
      have hpy : p.1 ≠ y := by rintro he; exact h3 (he ▸ hyu'.symm)
      have hpy' : p'.1 ≠ y := by rintro he; exact h3' (he ▸ hyu'.symm)
      -- the colour `δ`
      set E : Finset (Option (Fin G.maxDegree)) := insert (some α) (insert (c.col u p.2)
        (insert (c.col u p'.2) ((M.image fun q => c.col q.2 q.1) ∪
          ((M.image Prod.snd).image fun z => c.col u z)))) with hEdef
      set E' := univ.filter fun δ : Fin G.maxDegree => some δ ∈ E
      have hE' : #E' ≤ #E := card_le_card_of_injOn some (fun δ hδ => by simpa [E'] using hδ)
        (fun a _ b _ h => Option.some_injective _ h)
      have hE : #E ≤ 3 + #M + #M := by
        rw [hEdef]
        have h1 := card_insert_le (some α) (insert (c.col u p.2)
          (insert (c.col u p'.2) ((M.image fun q => c.col q.2 q.1) ∪
            ((M.image Prod.snd).image fun z => c.col u z))))
        have h2 := card_insert_le (c.col u p.2)
          (insert (c.col u p'.2) ((M.image fun q => c.col q.2 q.1) ∪
            ((M.image Prod.snd).image fun z => c.col u z)))
        have h3 := card_insert_le (c.col u p'.2) ((M.image fun q => c.col q.2 q.1) ∪
            ((M.image Prod.snd).image fun z => c.col u z))
        have h4 := card_union_le (M.image fun q => c.col q.2 q.1)
            ((M.image Prod.snd).image fun z => c.col u z)
        have h5 : #(M.image fun q => c.col q.2 q.1) ≤ #M := card_image_le
        have h6 : #((M.image Prod.snd).image fun z => c.col u z) ≤ #M :=
          card_image_le.trans card_image_le
        omega
      have hP1 := card_present hcm h4 hpy
      have hP2 := card_present hcm h4' hpy'
      have hmx := card_missing_left hcm
      obtain ⟨δ, hδx, hδn⟩ := exists_mem_notMem_of_card_lt_card
        (s := (univ \ missing c p.1) ∪ (univ \ missing c p'.1) ∪ E') (t := missing c x) (by
          have h1 := card_union_le ((univ \ missing c p.1) ∪ (univ \ missing c p'.1)) E'
          have h2 := card_union_le (univ \ missing c p.1) (univ \ missing c p'.1)
          omega)
      simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not, E', mem_filter] at hδn
      obtain ⟨⟨hδ1, hδ2⟩, hδE⟩ := hδn
      rw [mem_missing] at hδx hδ1 hδ2
      simp only [hEdef, mem_insert, mem_union, mem_image, not_or, not_exists, not_and] at hδE
      obtain ⟨hδα, hδz1, hδz2, hδM1, hδM2⟩ := hδE
      have key : ∀ q ∈ Rem, c.IsFree q.1 δ → c.col q.2 q.1 = some γ → c.col u q.2 ≠ some δ →
          ¬ (c.kempeGraph δ γ).Reachable x q.1 → False := by
        intro q hq hδq hqγ hδz hr
        obtain ⟨hqP, k1, k2, k3, k4, k5, k6⟩ := mem_filter.1 hq
        obtain ⟨hqd, hqu, huq, hqq⟩ := mem_Pset.1 hqP
        obtain ⟨c', hv', hM'⟩ := improve2 hG hv hM huq k1 hqq hqd k3 hqu k4 k2 k6 k5 hqγ
          (by obtain ⟨γ'', h'', hA''⟩ := hRem1 q hq; rw [hqγ] at h''; cases h''; exact hA'')
          hδx hδq hr (by rw [hyu]; exact fun h => hδα h.symm) hδz
          (fun r hr => ⟨fun h => hδM1 r hr h, fun h => hδM2 r.2 ⟨r, hr, rfl⟩ h⟩)
        exact hins c' q.1 q.2 hv' k6 k5 hM'
      by_cases hr1 : (c.kempeGraph δ γ).Reachable x p.1
      · refine key p' hp' hδ2 hγ' (fun h => hδz2 h.symm) fun hr2 => ?_
        exact not_three_linked c (α := δ) (β := γ) (Ne.symm h4) (Ne.symm h4') htt
          (Or.inl hδx) (Or.inl hδ1) (Or.inl hδ2) hr1 hr2
      · exact key p hp hδ1 hγ (fun h => hδz1 h.symm) hr1
  -- total
  have u0 := card_le_card hsub
  have u1 := card_union_le (C1 ∪ C2 ∪ C3 ∪ C4 ∪ C5 ∪ C6) Rem
  have u2 := card_union_le (C1 ∪ C2 ∪ C3 ∪ C4 ∪ C5) C6
  have u3 := card_union_le (C1 ∪ C2 ∪ C3 ∪ C4) C5
  have u4 := card_union_le (C1 ∪ C2 ∪ C3) C4
  have u5 := card_union_le (C1 ∪ C2) C3
  have u6 := card_union_le C1 C2
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1] at hC1 hC5; rw [e2, e1] at hC2; rw [e1] at hC3; rw [e2] at hRem
  have := ep_arith m #M hMle
  nlinarith

/-! ### Counting (start, middle) pairs -/

/-- **(start, middle) pairs.** Every start `t` with `d(t) ≤ D` and every edge `t z` give
`|φ̄(t)| = Δ + 1 - d(t)` endpoints `w` (`φ ∈ C(tz)`, `w` the `α`-neighbour of `z`); at each
endpoint the pairs `(t, z)` are bounded by `endpoint_bound`. Hence
`Σ_{d(t) ≤ D} d(t) (Δ + 1 - d(t)) ≤ (6D² + 3D) n`. -/
theorem trip_bound (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    {D : ℕ} (hD : 2 ≤ D) (hΔ : 7 * D + 9 ≤ G.maxDegree) :
    ∑ t ∈ univ.filter (fun t => G.degree t ≤ D), G.degree t * (G.maxDegree + 1 - G.degree t) ≤
      Fintype.card V * (6 * D ^ 2 + 3 * D) := by
  classical
  have hex : ∀ t z, G.Adj t z → ∃ φ : PEC G (Fin G.maxDegree), IsColMinus φ t z :=
    fun t z h => exists_colMinus_of_colorable h (hcrit t z h)
  have : Nonempty (PEC G (Fin G.maxDegree)) := ⟨PEC.empty G _⟩
  choose! φ hφ using hex
  set Q : V × V → V → Prop := fun p w => G.degree p.1 ≤ D ∧ G.Adj p.1 p.2 ∧
    ∃ α, (φ p.1 p.2).IsFree p.1 α ∧ (φ p.1 p.2).col p.2 w = some α with hQ
  -- at each endpoint
  have hw : ∀ w, #((univ : Finset (V × V)).filter fun p => Q p w) ≤ 6 * D ^ 2 + 3 * D := by
    intro w
    rcases ((univ : Finset (V × V)).filter fun p => Q p w).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · rw [h0, card_empty]; exact Nat.zero_le _
    obtain ⟨hd₀, hadj₀, α₀, hα₀, hw₀⟩ := (mem_filter.1 hp₀).2
    have hb := endpoint_bound hG hcrit hD hΔ (x := p₀.1) (y := p₀.2) (u := w)
      ⟨hφ _ _ hadj₀, α₀, hw₀, hα₀⟩ hd₀
    refine le_trans (card_le_card fun p hp => ?_) hb
    obtain ⟨hd, hadj, α, hα, hwα⟩ := (mem_filter.1 hp).2
    refine mem_Pset.2 ⟨hd, ?_, ((φ p.1 p.2).col_adj hwα).symm, hadj.symm⟩
    rintro rfl
    rw [PEC.col_symm, (hφ _ _ hadj).uncol] at hwα; cases hwα
  -- at each (start, middle) pair
  have hp : ∀ p : V × V, #((univ : Finset V).filter (Q p)) =
      if G.degree p.1 ≤ D ∧ G.Adj p.1 p.2 then G.maxDegree + 1 - G.degree p.1 else 0 := by
    intro p
    split_ifs with h
    · have hcm := hφ _ _ h.2
      have h1 := card_missing_left hcm
      rw [show G.maxDegree + 1 - G.degree p.1 = #(missing (φ p.1 p.2) p.1) by omega]
      refine Finset.card_bij (fun w _ => ((φ p.1 p.2).col p.2 w).getD ⟨0, by omega⟩) ?_ ?_ ?_
      · intro w hw
        obtain ⟨-, -, α, hα, hwα⟩ := (mem_filter.1 hw).2
        simp only [hwα, Option.getD_some]; exact mem_missing.2 hα
      · intro w hw w' hw' he
        obtain ⟨-, -, α, hα, hwα⟩ := (mem_filter.1 hw).2
        obtain ⟨-, -, α', hα', hwα'⟩ := (mem_filter.1 hw').2
        simp only [hwα, hwα', Option.getD_some] at he
        subst he
        exact (φ p.1 p.2).col_proper hwα hwα'
      · intro α hα
        have hnz : ¬ (φ p.1 p.2).IsFree p.2 α := fun hz => hole_disjoint hG hcm (mem_missing.1 hα) hz
        unfold PEC.IsFree at hnz
        push Not at hnz
        obtain ⟨w, hwα⟩ := hnz
        exact ⟨w, mem_filter.2 ⟨mem_univ _, h.1, h.2, α, mem_missing.1 hα, hwα⟩,
          by simp [hwα]⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ hq
      exact h ⟨hq.1, hq.2.1⟩
  have hswap : ∑ w : V, #((univ : Finset (V × V)).filter fun p => Q p w) =
      ∑ p : V × V, #((univ : Finset V).filter (Q p)) :=
    sum_card_filter_comm (univ : Finset V) (univ : Finset (V × V)) (fun w p => Q p w)
  have hsum : ∑ p : V × V, #((univ : Finset V).filter (Q p)) =
      ∑ t ∈ univ.filter (fun t => G.degree t ≤ D), G.degree t * (G.maxDegree + 1 - G.degree t) := by
    simp only [hp]
    rw [Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (fun t => G.degree t ≤ D)]
    have h0 : ∑ t ∈ univ.filter (fun t => ¬ G.degree t ≤ D), ∑ z : V,
        (if G.degree (t, z).1 ≤ D ∧ G.Adj (t, z).1 (t, z).2 then
          G.maxDegree + 1 - G.degree (t, z).1 else 0) = 0 :=
      sum_eq_zero fun t ht => sum_eq_zero fun z _ => by
        rw [if_neg fun h => (mem_filter.1 ht).2 h.1]
    rw [h0, add_zero]
    refine sum_congr rfl fun t ht => ?_
    have htD := (mem_filter.1 ht).2
    simp only [htD, true_and]
    rw [← sum_filter, Finset.sum_const_nat (m := G.maxDegree + 1 - G.degree t) (fun z _ => rfl)]
    congr 1
    rw [← card_neighborFinset_eq_degree]
    congr 1; ext z; simp
  rw [← hsum, ← hswap]
  calc ∑ w : V, #((univ : Finset (V × V)).filter fun p => Q p w) ≤ ∑ _w : V, (6 * D ^ 2 + 3 * D) :=
        sum_le_sum fun w _ => hw w
    _ = Fintype.card V * (6 * D ^ 2 + 3 * D) := by simp

/-- **LOW by Abel summation** (sharper than the halving recursion `low_count`): if every degree
is at least `2`, then `#{t : d(t) ≤ D} · (Δ + 1 - D) ≤ 12 D n` whenever `Δ ≥ 7D + 9`.
With `N(j) = #{d ≤ j}`, `F(j) = Σ_{d(t) ≤ j} d(t)` and `Δ' = Δ + 1 - D`: `F(j) Δ' ≤ (6j² + 3j) n`
(`trip_bound`), and `N(j) - F(j)/j` grows by `F(j)/(j(j+1)) ≤ 6n/Δ'` per step. -/
theorem low_count12 (hG : IsClassTwo G)
    (hcrit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree)
    (hdeg : ∀ v, 2 ≤ G.degree v) (D : ℕ) (hD1 : 1 ≤ D) (hΔ : 7 * D + 9 ≤ G.maxDegree) :
    #((univ : Finset V).filter fun t => G.degree t ≤ D) * (G.maxDegree + 1 - D) ≤
      12 * D * Fintype.card V := by
  classical
  set n := Fintype.card V
  set Δ' : ℕ := G.maxDegree + 1 - D with hΔ'
  have hΔ'0 : (0 : ℝ) < Δ' := by
    have : 0 < Δ' := by omega
    exact_mod_cast this
  let N : ℕ → ℝ := fun j => (#((univ : Finset V).filter fun t => G.degree t ≤ j) : ℝ)
  let F : ℕ → ℝ := fun j => ∑ t ∈ (univ : Finset V).filter (fun t => G.degree t ≤ j), (G.degree t : ℝ)
  have hF0 : ∀ j, 0 ≤ F j := fun j => sum_nonneg fun _ _ => Nat.cast_nonneg _
  -- `F(j) Δ' ≤ (6j² + 3j) n` for `2 ≤ j ≤ D`
  have hFj : ∀ j, 2 ≤ j → j ≤ D → F j * Δ' ≤ (6 * (j : ℝ) ^ 2 + 3 * j) * n := by
    intro j hj2 hjD
    have htrip := trip_bound hG hcrit hj2 (by omega : 7 * j + 9 ≤ G.maxDegree)
    have h1 : ∑ t ∈ (univ : Finset V).filter (fun t => G.degree t ≤ j), G.degree t * Δ' ≤
        ∑ t ∈ (univ : Finset V).filter (fun t => G.degree t ≤ j),
          G.degree t * (G.maxDegree + 1 - G.degree t) :=
      sum_le_sum fun t ht => Nat.mul_le_mul_left _ (by have := (mem_filter.1 ht).2; omega)
    have h2 : ((∑ t ∈ (univ : Finset V).filter (fun t => G.degree t ≤ j), G.degree t * Δ' : ℕ) : ℝ) ≤
        ((n * (6 * j ^ 2 + 3 * j) : ℕ) : ℝ) := by exact_mod_cast h1.trans htrip
    push_cast at h2
    simp only [F, sum_mul]
    linarith
  have hF1 : F 1 = 0 := sum_eq_zero fun t ht => by
    have := (mem_filter.1 ht).2; have := hdeg t; omega
  have hN1 : N 1 = 0 := by
    simp only [N, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro t _ h; have := hdeg t; omega
  -- the increments
  have hstep : ∀ j, 1 ≤ j → N (j + 1) - F (j + 1) / (j + 1 : ℕ) = N j - F j / j + F j / (j * (j + 1)) := by
    intro j hj
    set c : ℝ := (((univ : Finset V).filter fun t => G.degree t = j + 1).card : ℝ) with hc
    have hN : N (j + 1) = N j + c := by
      simp only [N, hc]
      rw [← Nat.cast_add, ← card_union_of_disjoint]
      · congr 2; ext t; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      · rw [Finset.disjoint_left]; intro t h1 h2; simp only [mem_filter] at h1 h2; omega
    have hF : F (j + 1) = F j + (j + 1) * c := by
      simp only [F, hc]
      have : (univ : Finset V).filter (fun t => G.degree t ≤ j + 1) =
          (univ.filter fun t => G.degree t ≤ j) ∪ (univ.filter fun t => G.degree t = j + 1) := by
        ext t; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      rw [this, sum_union]
      · congr 1
        rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]]
        rw [sum_const, nsmul_eq_mul]; push_cast; ring
      · rw [Finset.disjoint_left]; intro t h1 h2; simp only [mem_filter] at h1 h2; omega
    rw [hN, hF]
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    push_cast
    field_simp
    ring
  -- the potential bound
  have hpot : ∀ j, 1 ≤ j → j ≤ D → (N j - F j / j) * Δ' ≤ 6 * ((j : ℝ) - 1) * n := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rw [hN1, hF1]; simp
    | succ j hj ih =>
      intro hjD
      have ih' := ih (by omega)
      rw [hstep j hj]
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hinc : F j / (j * (j + 1)) * Δ' ≤ 6 * n := by
        rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · have : j = 1 := by omega
          subst this; rw [hF1]; simp
        · have h := hFj j hj2 (by omega)
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
      push_cast
      nlinarith
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hfin : N D * Δ' ≤ (12 * D - 3) * n := by
    have h1 := hpot D hD1 le_rfl
    have h2 : F D / D * Δ' ≤ (6 * D + 3) * n := by
      rcases Nat.lt_or_ge D 2 with hD2 | hD2
      · have : D = 1 := by omega
        subst this; rw [hF1]; simp; positivity
      · have h := hFj D hD2 le_rfl
        rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
        nlinarith
    have : N D * Δ' = (N D - F D / D) * Δ' + F D / D * Δ' := by ring
    nlinarith
  have hfinal : (N D * Δ' : ℝ) ≤ 12 * (D : ℝ) * n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have : ((#((univ : Finset V).filter fun t => G.degree t ≤ D) * Δ' : ℕ) : ℝ) ≤ ((12 * D * n : ℕ) : ℝ) := by
    push_cast; exact hfinal
  exact_mod_cast this

end Caochen.Q4
