/-
Caochen middle range, lower-middle regime: M1, K8 Case A, LM1-LM9, MID for k <= d <= e Delta / 2.

Part of the Cao-Chen formalisation of this project (bespoke code, Apache-2.0 compatible).
Concatenation order for a single-file build: Toolkit.lean, Tools.lean, MidLower.lean
(drop the import line and the set_option header of every file but the first).
-/
import OverfullExplicit.CaoChen.Tools

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# Caochen middle range, part 1: low-vertex counting, M1, K8 Case A, LM1, LM2, LM3

-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Low vertices miss many colours -/

/-- A low vertex outside the hole misses more than `eΔ` colours. -/
theorem low_card_missing {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {a b t : V} (hcm : IsColMinus c a b) (ha : t ≠ a) (hb : t ≠ b)
    (ht : (G.degree t : ℝ) < q) : e * G.maxDegree < #(missing c t) := by
  have h := card_missing_of_ne hcm ha hb
  have h' : (#(missing c t) : ℝ) + G.degree t = G.maxDegree := by exact_mod_cast h
  rw [hq] at ht; linarith

/-- A low hole endpoint misses more than `eΔ + 1` colours. -/
theorem low_card_missing_left {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
    (ht : (G.degree a : ℝ) < q) : e * G.maxDegree + 1 < #(missing c a) := by
  have h := card_missing_left hcm
  have h' : (#(missing c a) : ℝ) + G.degree a = G.maxDegree + 1 := by exact_mod_cast h
  rw [hq] at ht; linarith

/-! ### M1: the overlap bound -/

/-- **M1.** For low `x`, `y ∈ N(x)` and `c ∈ C(xy)`: `|bad(y) ∩ missing(x)| + 2 ≤ ⌈1/e⌉`. -/
theorem overlap_bound (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q) :
    #(bad c q y ∩ missing c x) + 2 ≤ ⌈1 / e⌉₊ := by
  classical
  set W := (lowNbrs G q y).filter fun t => ∃ γ, c.col y t = some γ ∧ c.IsFree x γ with hWdef
  -- the overlap injects into W
  have hsub : bad c q y ∩ missing c x ⊆
      univ.filter fun γ => ∃ t ∈ W, c.col y t = some γ := by
    intro γ hγ
    rw [mem_inter, bad, mem_union] at hγ
    obtain ⟨hb, hmx⟩ := hγ
    rw [mem_missing] at hmx
    rcases hb with hmy | hcol
    · exact (hole_disjoint hG hcm hmx (mem_missing.1 hmy)).elim
    · simp only [mem_filter, mem_univ, true_and] at hcol ⊢
      obtain ⟨t, ht, hct⟩ := hcol
      exact ⟨t, mem_filter.2 ⟨ht, γ, hct, hmx⟩, hct⟩
  have hcardW : #(bad c q y ∩ missing c x) ≤ #W := by
    refine (card_le_card hsub).trans ?_
    rw [card_edgeColours]; exact card_filter_le _ _
  have hxW : x ∉ W := by
    intro h
    obtain ⟨γ, hγ, -⟩ := (mem_filter.1 h).2
    rw [c.col_symm, hcm.uncol] at hγ; cases hγ
  have hstar := star_multifan_bound hG hcm.symm W hxW (fun t ht => (mem_filter.1 ht).2)
  have hlowt : ∀ t ∈ W, e * G.maxDegree < #(missing c t) := by
    intro t ht
    have ht' := mem_filter.1 ht
    have hadj := (mem_lowNbrs.1 ht'.1)
    refine low_card_missing hq hcm ?_ hadj.1.ne.symm hadj.2
    rintro rfl; exact hxW ht
  have hxm := low_card_missing_left hq hcm hx
  have hsum : (#W : ℝ) * (e * G.maxDegree) ≤ ∑ t ∈ W, (#(missing c t) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun t ht => (hlowt t ht).le
  have hstar' : (#(missing c y) : ℝ) + #(missing c x) + ∑ t ∈ W, (#(missing c t) : ℝ) ≤
      G.maxDegree := by exact_mod_cast hstar
  have hΔ : (0 : ℝ) < G.maxDegree := by
    have : 0 < G.maxDegree := lt_of_lt_of_le (G.degree_pos_iff_exists_adj x |>.2 ⟨y, hcm.adj⟩)
      (G.degree_le_maxDegree x)
    exact_mod_cast this
  -- (|W| + 1) e Δ < Δ
  have hkey : ((#W : ℝ) + 1) * e < 1 := by
    have h1 : ((#W : ℝ) + 1) * (e * G.maxDegree) < G.maxDegree := by
      have : (0 : ℝ) ≤ #(missing c y) := Nat.cast_nonneg _
      nlinarith
    have h2 : ((#W : ℝ) + 1) * e * G.maxDegree < 1 * G.maxDegree := by linarith
    exact lt_of_mul_lt_mul_right h2 hΔ.le
  have hlt : (#W : ℝ) + 1 < 1 / e := by rw [lt_div_iff₀ he]; linarith
  have hceil : #W + 1 < ⌈1 / e⌉₊ := by
    rw [Nat.lt_ceil]; push_cast; exact hlt
  omega

/-- **M1, second form.** `|Sel(x,y)| + ⌈1/e⌉ ≥ cost(y) + 2`. -/
theorem card_Sel_ge (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q) :
    cost G q y + 2 ≤ #(Sel c q x y) + ⌈1 / e⌉₊ := by
  have h1 := card_Sel_add hcm q
  have h2 := card_bad_right hcm q hx
  have h3 := overlap_bound hG he hq hcm hx
  omega

/-! ### K8, Case A -/

/-! ### LM1, LM2, LM3 (lower-middle regime) -/

/-- **LM1.** For `ψ ∈ C(xz)`, `α` missing at `x` and `w` the `α`-neighbour of `z`:
`|missing(w)| + 2 ≤ d(x)`. -/
theorem fan_nbr_card_missing (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x z w : V}
    (hcm : IsColMinus c x z) {α : Fin G.maxDegree} (hα : c.IsFree x α)
    (hw : c.col z w = some α) : #(missing c w) + 2 ≤ G.degree x := by
  have hwx : w ≠ x := by
    rintro rfl; rw [c.col_symm, hcm.uncol] at hw; cases hw
  have hstar := star_multifan_bound hG hcm.symm {w} (by simpa using hwx.symm)
    (by intro t ht; rw [mem_singleton] at ht; subst ht; exact ⟨α, hw, hα⟩)
  rw [sum_singleton] at hstar
  have h1 := card_missing_left hcm
  have h2 := card_missing_right hcm
  have h3 := G.degree_le_maxDegree z
  omega

/-- In `ψ ∈ C(xz)` with `d(x) ≤ eΔ + 2`, no bad colour of `z` is missing at `x`
(core of LM2 and LM3). -/
theorem bad_disjoint_missing (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x z : V} (hcm : IsColMinus c x z)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree + 2) :
    Disjoint (bad c q z) (missing c x) := by
  rw [Finset.disjoint_left]
  intro γ hb hmx
  rw [mem_missing] at hmx
  rw [bad, mem_union] at hb
  rcases hb with hmz | hcol
  · exact hole_disjoint hG hcm hmx (mem_missing.1 hmz)
  · simp only [mem_filter, mem_univ, true_and] at hcol
    obtain ⟨t, ht, hct⟩ := hcol
    have hadj := mem_lowNbrs.1 ht
    have htx : t ≠ x := by rintro rfl; rw [c.col_symm, hcm.uncol] at hct; cases hct
    have h1 := fan_nbr_card_missing hG hcm hmx hct
    have h2 := low_card_missing hq hcm htx hadj.1.ne.symm hadj.2
    have h1' : (#(missing c t) : ℝ) + 2 ≤ G.degree x := by exact_mod_cast h1
    linarith

/-- **LM3.** In `c ∈ C(xy)` with `x` low and `d(x) ≤ eΔ + 2`: `|Sel(x,y)| = cost(y)`. -/
theorem card_Sel_eq (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y)
    (hx : (G.degree x : ℝ) < q) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree + 2) :
    #(Sel c q x y) = cost G q y := by
  have h1 := card_Sel_add hcm q
  have h2 := card_bad_right hcm q hx
  have h3 : bad c q y ∩ missing c x = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (bad_disjoint_missing hG hq hcm hdx)
  rw [h3, card_empty] at h1
  omega

end Caochen

/-!
# Caochen middle range, part 2: LM4 (normalisation)
-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex all of whose edges keep their colours keeps its missing set. -/
theorem isFree_iff_of_col_eq {C : Type*} {c c' : PEC G C} {v : V}
    (h : ∀ u, c'.col v u = c.col v u) (δ : C) : c'.IsFree v δ ↔ c.IsFree v δ := by
  constructor
  · intro hv u hu; exact hv u (by rw [h u]; exact hu)
  · intro hv u hu; exact hv u (by rw [← h u]; exact hu)

/-- Where a Kempe swap changes an edge, the edge lies on the swapped component. -/
theorem kempeSwap_col_ne_imp {C : Type*} [DecidableEq C] (c : PEC G C) (a b : C) (w u v : V)
    (h : (c.kempeSwap a b w).col u v ≠ c.col u v) : (c.kempeGraph a b).Reachable w u := by
  simp only [kempeSwap_col, kempeSwapFun] at h
  split_ifs at h with hr
  · exact hr.1
  · exact absurd rfl h

/-- **LM4 (normalisation).** Let `c ∈ C(xy)`, `w ∉ {x,y}` with `c(yw) = γ`, `η` missing at `y`
and `α'` missing at `x` and at `w`. Swapping `P_w(α', η)` and recolouring `yw` with `η` gives
`c₂ ∈ C(xy)` such that: `c₂` agrees with `c` off `{α', η, γ}`; every edge that changes lies on
`P_w(α', η)` or is `yw`; `P_w(α', η)` avoids `x` and `y`; `x` keeps its missing set; at `y`,
`γ` becomes missing, `η` becomes present, and every other colour keeps its status. -/
theorem normalise (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y w : V}
    (hcm : IsColMinus c x y) (hwx : w ≠ x) (hwy : w ≠ y) {γ η α' : Fin G.maxDegree}
    (hyw : c.col y w = some γ) (hη : c.IsFree y η) (hα'x : c.IsFree x α')
    (hα'w : c.IsFree w α') :
    ∃ c₂ : PEC G (Fin G.maxDegree), IsColMinus c₂ x y ∧ AgreeOff {α', η, γ} c c₂ ∧
      ¬ (c.kempeGraph α' η).Reachable w x ∧ ¬ (c.kempeGraph α' η).Reachable w y ∧
      (∀ u v, c₂.col u v ≠ c.col u v →
        (c.kempeGraph α' η).Reachable w u ∨ (u = y ∧ v = w) ∨ (u = w ∧ v = y)) ∧
      (∀ δ, c₂.IsFree x δ ↔ c.IsFree x δ) ∧ c₂.IsFree y γ ∧ c₂.col y w = some η ∧
      (∀ δ, δ ≠ γ → δ ≠ η → (c₂.IsFree y δ ↔ c.IsFree y δ)) := by
  have hxy : x ≠ y := hcm.adj.ne
  have hlink := hole_linked hG hcm hα'x hη
  have hnx : ¬ (c.kempeGraph α' η).Reachable w x := fun h =>
    not_three_linked c hxy hwx.symm hwy.symm (Or.inl hα'x) (Or.inr hη) (Or.inl hα'w) hlink
      (h.symm)
  have hny : ¬ (c.kempeGraph α' η).Reachable w y := fun h => hnx (h.trans hlink.symm)
  have hγα : γ ≠ α' := by rintro rfl; exact hα'w y (by rw [c.col_symm]; exact hyw)
  have hγη : γ ≠ η := by rintro rfl; exact hη w hyw
  set c₁ := c.kempeSwap α' η w with hc₁
  have hcm₁ : IsColMinus c₁ x y := kempeSwap_isColMinus hcm hnx
  have hw₁ : c₁.IsFree w η := by
    rw [hc₁, isFree_kempeSwap_of_reachable c α' η (Reachable.refl _), Equiv.swap_apply_right]
    exact hα'w
  have hy₁ : c₁.IsFree y η := by
    rw [hc₁, isFree_kempeSwap_of_not_reachable c α' η hny]; exact hη
  have hyw₁ : c₁.col y w = some γ := kempeSwap_col_of_ne c α' η w y w hyw hγα hγη
  have hadj : G.Adj y w := c.col_adj hyw
  set c₂ := c₁.setEdge η hadj hy₁ hw₁ with hc₂
  have hpair : ∀ u v, ¬ ((u = y ∧ v = w) ∨ (u = w ∧ v = y)) → c₂.col u v = c₁.col u v :=
    fun u v h => updFun_of_ne _ h
  have hc₂yw : c₂.col y w = some η := updFun_left _
  have hc₂wy : c₂.col w y = some η := updFun_right _
  -- differences
  have hdiff : ∀ u v, c₂.col u v ≠ c.col u v →
      (c.kempeGraph α' η).Reachable w u ∨ (u = y ∧ v = w) ∨ (u = w ∧ v = y) := by
    intro u v hne
    by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
    · exact Or.inr hp
    · rw [hpair u v hp] at hne
      exact Or.inl (kempeSwap_col_ne_imp c α' η w u v hne)
  have hcm₂ : IsColMinus c₂ x y := by
    refine ⟨hcm.adj, ?_, ?_⟩
    · rw [hpair x y (by tauto)]; exact hcm₁.uncol
    · intro u v huv hne
      by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
      · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hc₂yw]; exact Option.some_ne_none _
        · rw [hc₂wy]; exact Option.some_ne_none _
      · rw [hpair u v hp]; exact hcm₁.total u v huv hne
  have hagree₁ : AgreeOff {γ, η} c₁ c₂ := by
    refine AgreeOff.of_diff fun u v hne => ?_
    by_cases hp : (u = y ∧ v = w) ∨ (u = w ∧ v = y)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hyw₁, hc₂yw]
        exact ⟨fun δ h => by cases h; simp, fun δ h => by cases h; simp⟩
      · rw [c₁.col_symm, hyw₁, hc₂wy]
        exact ⟨fun δ h => by cases h; simp, fun δ h => by cases h; simp⟩
    · exact absurd (hpair u v hp).symm hne
  have hagree : AgreeOff {α', η, γ} c c₂ :=
    ((agreeOff_kempeSwap c α' η w).mono (by intro t; simp; tauto)).trans
      (hagree₁.mono (by intro t; simp; tauto))
  have hx₂ : ∀ δ, c₂.IsFree x δ ↔ c.IsFree x δ := by
    apply isFree_iff_of_col_eq
    intro u
    by_contra hne
    rcases hdiff x u hne with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hnx h
    · exact hxy h
    · exact hwx h.symm
  refine ⟨c₂, hcm₂, hagree, hnx, hny, hdiff, hx₂, ?_, hc₂yw, ?_⟩
  · exact isFree_setEdge_old c₁ η hadj hy₁ hw₁ hyw₁
  · intro δ hδγ hδη
    by_cases hδα : δ = α'
    · subst hδα
      constructor
      · intro h; exact absurd h (fun h' => hole_disjoint hG hcm₂ ((hx₂ δ).2 hα'x) h')
      · intro h; exact absurd h (fun h' => hole_disjoint hG hcm hα'x h')
    · exact (hagree.isFree_iff (by simp [hδα, hδη, hδγ]) y).symm

end Caochen

/-!
# Caochen middle range, part 3: abundance, reduction of rows to type F, LM5
-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Abundance.** For `c ∈ C(xy)` and any `v`: `|missing v| ≤ |missing v ∩ missing x| + d(x) - 1`. -/
theorem abundance {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (v : V) :
    #(missing c v) + 1 ≤ #(missing c v ∩ missing c x) + G.degree x := by
  have h1 := card_sdiff_add_card_inter (missing c v) (missing c x)
  have h2 : #(missing c v \ missing c x) + #(missing c x) ≤ G.maxDegree := by
    rw [← card_union_of_disjoint (disjoint_sdiff_self_left)]
    exact (card_le_univ _).trans (by simp)
  have h3 := card_missing_left hcm
  omega

/-- Abundance for a low vertex in the lower-middle regime: at least two colours are missing at
both `v` and `x`. -/
theorem two_le_common {e q : ℝ} (hq : q = (1 - e) * G.maxDegree) (hc2 : 2 ≤ e * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y v : V} (hcm : IsColMinus c x y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hv : (G.degree v : ℝ) < q) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2) :
    2 ≤ #(missing c v ∩ missing c x) := by
  have h1 := abundance hcm v
  have h2 := low_card_missing hq hcm hvx hvy hv
  have h1' : (#(missing c v) : ℝ) + 1 ≤ #(missing c v ∩ missing c x) + G.degree x := by
    exact_mod_cast h1
  have : (1 : ℝ) < #(missing c v ∩ missing c x) := by linarith
  have : 1 < #(missing c v ∩ missing c x) := by exact_mod_cast this
  omega

theorem mem_Sel {k : ℕ} {c : PEC G (Fin k)} {q : ℝ} {x y z : V} :
    z ∈ Sel c q x y ↔ z ≠ y ∧ G.Adj x z ∧ ∃ γ ∈ bad c q y, c.col x z = some γ := by
  simp [Sel, and_assoc]

/-- **Reduction to type F** (LM4 applied to a row). In the lower-middle regime, for a row
`z ∈ Sel(x,y)` with `c(xz) = γ` and any colour `β₀`, there are `c₂ ∈ C(xy)` and a colour set
`T` such that `c₂` agrees with `c` off `T`, `x` keeps its missing set, `c₂(xz) = γ` is missing at
`y` (so `z` is a type-F row of `c₂`), and `β₀ ∉ T` whenever `β₀` is missing at `x` and `β₀ ≠ γ`. -/
theorem to_typeF (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {γ : Fin G.maxDegree} (hγ : c.col x z = some γ)
    (β₀ β₁ : Fin G.maxDegree) (hη₁ : ∃ η, c.IsFree y η ∧ η ≠ β₁) :
    ∃ c₂ : PEC G (Fin G.maxDegree), ∃ T : Finset (Fin G.maxDegree),
      IsColMinus c₂ x y ∧ AgreeOff T c c₂ ∧ (∀ δ, c₂.IsFree x δ ↔ c.IsFree x δ) ∧
      c₂.col x z = some γ ∧ c₂.IsFree y γ ∧ (c.IsFree x β₀ → β₀ ≠ γ → β₀ ∉ T) ∧
      (¬ c.IsFree x β₁ → β₁ ≠ γ → β₁ ∉ T) := by
  obtain ⟨hzy, hxz, γ', hγ'b, hγ'⟩ := mem_Sel.1 hz
  rw [hγ] at hγ'; cases hγ'
  rw [bad, mem_union] at hγ'b
  rcases hγ'b with hF | hL
  · exact ⟨c, ∅, hcm, AgreeOff.refl _ _, fun _ => Iff.rfl, hγ, mem_missing.1 hF,
      fun _ _ => Finset.notMem_empty _, fun _ _ => Finset.notMem_empty _⟩
  simp only [mem_filter, mem_univ, true_and] at hL
  obtain ⟨w, hw, hyw⟩ := hL
  have hwl := mem_lowNbrs.1 hw
  have hwy : w ≠ y := hwl.1.ne.symm
  have hwx : w ≠ x := by rintro rfl; rw [c.col_symm, hcm.uncol] at hyw; cases hyw
  obtain ⟨η, hη, hηβ₁⟩ := hη₁
  have h2 := two_le_common hq hc2 hcm hwx hwy hwl.2 hdx
  obtain ⟨α', hα'mem, hα'β⟩ : ∃ α' ∈ missing c w ∩ missing c x, α' ≠ β₀ := by
    by_contra hcon
    push Not at hcon
    have : missing c w ∩ missing c x ⊆ {β₀} := fun a ha => by
      rw [mem_singleton]; exact hcon a ha
    have := card_le_card this
    rw [card_singleton] at this
    omega
  rw [mem_inter, mem_missing, mem_missing] at hα'mem
  obtain ⟨c₂, hcm₂, hagree, hnx, hny, hdiff, hx₂, hyγ, -, -⟩ :=
    normalise hG hcm hwx hwy hyw hη hα'mem.2 hα'mem.1
  refine ⟨c₂, {α', η, γ}, hcm₂, hagree, hx₂, ?_, hyγ, ?_, ?_⟩
  · by_contra hne
    have hne' : c₂.col x z ≠ c.col x z := by rw [hγ]; exact hne
    rcases hdiff x z hne' with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hnx h
    · exact hcm.adj.ne h
    · exact hwx h.symm
  · intro hβx hβγ
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨hα'β.symm, fun h => ?_, hβγ⟩
    subst h
    exact hole_disjoint hG hcm hβx hη
  · intro hβx hβγ
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hβx (h ▸ hα'mem.2), hηβ₁.symm, hβγ⟩

/-- **LM5 (i).** In the lower-middle regime no row `z ∈ Sel(x,y)` misses a colour of
`A = missing(x)`. -/
theorem sel_not_free (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {β : Fin G.maxDegree} (hβx : c.IsFree x β) (hβz : c.IsFree z β) :
    False := by
  obtain ⟨hzy, hxz, γ, -, hγ⟩ := mem_Sel.1 hz
  have hβγ : β ≠ γ := by
    rintro rfl; exact hβz x (by rw [c.col_symm]; exact hγ)
  obtain ⟨c₂, T, hcm₂, hagree, hx₂, hγ₂, hyγ, hT, -⟩ := to_typeF hG hq hc2 hcm hdx hz hγ β β
    (by obtain ⟨η, hη⟩ := hcm.exists_free_right
        exact ⟨η, hη, fun h => hole_disjoint hG hcm hβx (h ▸ hη)⟩)
  have hβT := hT hβx hβγ
  have hβz₂ : c₂.IsFree z β := (hagree.isFree_iff hβT z).1 hβz
  have hβx₂ : c₂.IsFree x β := (hx₂ β).2 hβx
  have hel := star_multifan_elem hG hcm₂ {z} (by simpa using hzy.symm)
    (by intro t ht; rw [mem_singleton] at ht; subst ht; exact ⟨γ, hγ₂, hyγ⟩)
  exact hel x (by simp) z (by simp) hxz.ne β hβx₂ hβz₂

/-- **LM5 (ii).** In the lower-middle regime, for a row `z ∈ Sel(x,y)` no edge `zt` to a low
`t ≠ y` has a colour of `A = missing(x)`. -/
theorem sel_low_edge (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z t : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {β : Fin G.maxDegree} (hβx : c.IsFree x β)
    (hzt : c.col z t = some β) (ht : (G.degree t : ℝ) < q) (hty : t ≠ y) : False := by
  obtain ⟨hzy, hxz, γ, -, hγ⟩ := mem_Sel.1 hz
  have htx : t ≠ x := by
    rintro rfl; exact hβx z (by rw [c.col_symm]; exact hzt)
  have hβγ : β ≠ γ := by
    rintro rfl
    exact htx (c.col_proper hzt (by rw [c.col_symm]; exact hγ))
  obtain ⟨c₂, T, hcm₂, hagree, hx₂, hγ₂, hyγ, hT, -⟩ := to_typeF hG hq hc2 hcm hdx hz hγ β β
    (by obtain ⟨η, hη⟩ := hcm.exists_free_right
        exact ⟨η, hη, fun h => hole_disjoint hG hcm hβx (h ▸ hη)⟩)
  have hβT := hT hβx hβγ
  have hzt₂ : c₂.col z t = some β := (hagree z t β hβT).1 hzt
  have hβx₂ : c₂.IsFree x β := (hx₂ β).2 hβx
  have hK : IsK4 c₂ y x z t γ β :=
    ⟨hcm₂.symm, hγ₂, hzt₂, hyγ, Or.inr hβx₂, hzy.symm, hty.symm, htx.symm⟩
  have hdeg : G.degree x < G.maxDegree := by
    have hΔ : (0 : ℝ) ≤ G.maxDegree := Nat.cast_nonneg _
    have he : 0 ≤ e := by
      by_contra h; push Not at h; nlinarith
    have : (G.degree x : ℝ) < G.maxDegree := by rw [hq] at hx; nlinarith
    exact_mod_cast this
  have hel := hK.elementary hG (Or.inl hdeg)
  have hsum := sum_card_missing_le c₂ {x, t} (by
    intro u hu v hv huv γ' h1 h2
    exact hel u (by simp at hu ⊢; tauto) v (by simp at hv ⊢; tauto) huv γ' h1 h2)
  rw [sum_pair htx.symm] at hsum
  have h1 := card_missing_left hcm₂
  have h2 := low_card_missing hq hcm₂ htx hty ht
  have hsum' : (#(missing c₂ x) : ℝ) + #(missing c₂ t) ≤ G.maxDegree := by exact_mod_cast hsum
  have h1' : (#(missing c₂ x) : ℝ) + G.degree x = G.maxDegree + 1 := by exact_mod_cast h1
  linarith

end Caochen

/-!
# Caochen middle range, part 4: LM6 (Claim P)
-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Bad colours outside `T` are the same for colourings that agree off `T`. -/
theorem AgreeOff.mem_bad_iff {k : ℕ} {T : Finset (Fin k)} {c c' : PEC G (Fin k)}
    (h : AgreeOff T c c') (q : ℝ) (y : V) {γ : Fin k} (hγ : γ ∉ T) :
    γ ∈ bad c q y ↔ γ ∈ bad c' q y := by
  simp only [bad, mem_union, mem_missing, mem_filter, mem_univ, true_and,
    h.isFree_iff hγ y, h y _ γ hγ]

/-- **LM6 (Claim P).** In the lower-middle regime, let `z ∈ Sel(x,y)` with `c(xz) = γ`, and
let `zt` (with `t` low, `t ≠ y`) have a colour `β ≠ γ` present at `x`. Then for every `α`
missing at `x` and at `t`, the `(α,β)`-chain at `x` reaches `t`. -/
theorem claimP (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z t : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {γ β α : Fin G.maxDegree} (hγ : c.col x z = some γ) (hβγ : β ≠ γ)
    (hβx : ¬ c.IsFree x β) (hzt : c.col z t = some β) (ht : (G.degree t : ℝ) < q)
    (hty : t ≠ y) (hαx : c.IsFree x α) (hαt : c.IsFree t α) :
    (c.kempeGraph α β).Reachable x t := by
  by_contra hnr
  have hnr' : ¬ (c.kempeGraph α β).Reachable t x := fun h => hnr h.symm
  have hαβ : α ≠ β := by rintro rfl; exact hβx hαx
  have hαγ : α ≠ γ := by rintro rfl; exact hαx z hγ
  set c' := c.kempeSwap α β t with hc'
  have hcm' : IsColMinus c' x y := kempeSwap_isColMinus hcm hnr'
  have hxcol : ∀ u, c'.col x u = c.col x u := by
    intro u; by_contra hne; exact hnr' (kempeSwap_col_ne_imp c α β t x u hne)
  have hαx' : c'.IsFree x α := (isFree_iff_of_col_eq hxcol α).2 hαx
  have hγ' : c'.col x z = some γ := by rw [hxcol]; exact hγ
  have hT : γ ∉ ({α, β} : Finset (Fin G.maxDegree)) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨hαγ.symm, hβγ.symm⟩
  have hz' : z ∈ Sel c' q x y := by
    obtain ⟨hzy, hxz, γ', hγ'b, hγ''⟩ := mem_Sel.1 hz
    rw [hγ] at hγ''; cases hγ''
    exact mem_Sel.2 ⟨hzy, hxz, γ, ((agreeOff_kempeSwap c α β t).mem_bad_iff q y hT).1 hγ'b, hγ'⟩
  have hzt' : c'.col z t = some α := by
    rw [c'.col_symm, hc', kempeSwap_col, kempeSwapFun_of_reachable c α β (Reachable.refl t),
      c.col_symm, hzt]
    simp
  exact sel_low_edge hG hq hc2 hcm' hx hdx hz' hαx' hzt' ht hty

end Caochen

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- K2 for the two-leaf multifan `(x; y, z)`: if `c(xz)` is missing at `y`, then for `α`
missing at `x` and `β` missing at `z`, `x` and `z` are `(α,β)`-linked. -/
theorem fan2_linked (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hzy : z ≠ y) {γ : Fin G.maxDegree} (hγ : c.col x z = some γ)
    (hyγ : c.IsFree y γ) {α β : Fin G.maxDegree} (hα : c.IsFree x α) (hβ : c.IsFree z β) :
    (c.kempeGraph α β).Reachable x z := by
  let f : ℕ → V := fun i => if i = 0 then y else z
  have hF : IsMultifan c x 2 f := by
    refine ⟨by norm_num, hcm.uncol, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h0 : i = 0
      · simp [f, h0]; exact hcm.adj
      · simp [f, h0]; exact c.col_adj hγ
    · intro i hi j hj hij
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> simp [f, hi0, hj0] at hij <;> try omega
      · exact absurd hij.symm hzy
      · exact absurd hij hzy
    · intro i hi0 hi
      refine ⟨0, hi0, γ, ?_, ?_⟩
      · simp [f, show i ≠ 0 by omega]; exact hγ
      · simpa [f] using hyγ
  have := (multifan_elementary hG 2 c x f hcm hF).2.2 1 (by norm_num) α β hα (by simpa [f] using hβ)
  simpa [f] using this

/-- **LM7 (Claim M).** In the lower-middle regime, let `β` be present at `x`, `z ∈ Sel(x,y)`
with `c(xz) ≠ β` and `β` missing at `z`, and let some colour other than `β` be missing at `y`.
Then for every `α` missing at `x`, the `(α,β)`-chain at `x` reaches `z`. -/
theorem claimM (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2)
    (hz : z ∈ Sel c q x y) {γ β α : Fin G.maxDegree} (hγ : c.col x z = some γ) (hβγ : β ≠ γ)
    (hβx : ¬ c.IsFree x β) (hβz : c.IsFree z β) (hη : ∃ η, c.IsFree y η ∧ η ≠ β)
    (hαx : c.IsFree x α) : (c.kempeGraph α β).Reachable x z := by
  have hzy : z ≠ y := (mem_Sel.1 hz).1
  have hαγ : α ≠ γ := by rintro rfl; exact hαx z hγ
  obtain ⟨c₂, T, hcm₂, hagree, hx₂, hγ₂, hyγ, hTα, hTβ⟩ :=
    to_typeF hG hq hc2 hcm hdx hz hγ α β hη
  have hαT := hTα hαx hαγ
  have hβT := hTβ hβx hβγ
  have hlink := fan2_linked hG hcm₂ hzy hγ₂ hyγ ((hx₂ α).2 hαx) ((hagree.isFree_iff hβT z).1 hβz)
  rwa [← hagree.kempeGraph_eq hαT hβT] at hlink

end Caochen

/-!
# Caochen middle range, part 5: LM8 (multiplicity)
-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **LM8 (multiplicity).** In the lower-middle regime, a colour `β` present at `x`, with some
colour other than `β` missing at `y`, is bad for at most `1 + ⌈2/e⌉` rows `z ∈ Sel(x,y)` with
`c(xz) ≠ β`. -/
theorem multiplicity (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) (hc2 : 2 ≤ e * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2) {β : Fin G.maxDegree}
    (hβx : ¬ c.IsFree x β) (hη : ∃ η, c.IsFree y η ∧ η ≠ β) :
    #((Sel c q x y).filter fun z => c.col x z ≠ some β ∧ β ∈ bad c q z) ≤ 1 + ⌈2 / e⌉₊ := by
  classical
  set R := (Sel c q x y).filter fun z => c.col x z ≠ some β ∧ β ∈ bad c q z with hR
  have hRmem : ∀ z ∈ R, z ∈ Sel c q x y ∧ c.col x z ≠ some β ∧ β ∈ bad c q z := fun z hz =>
    mem_filter.1 hz |> fun h => ⟨h.1, h.2⟩
  -- every row has its colour γ_z ≠ β
  have hγ : ∀ z ∈ R, ∃ γ, c.col x z = some γ ∧ β ≠ γ := by
    intro z hz
    obtain ⟨hs, hne, -⟩ := hRmem z hz
    obtain ⟨-, -, γ, -, hγ⟩ := mem_Sel.1 hs
    exact ⟨γ, hγ, fun h => hne (h ▸ hγ)⟩
  obtain ⟨α, hα⟩ := hcm.exists_free_left
  set R1 := R.filter fun z => c.IsFree z β
  set R2 := R.filter fun z => c.col z y = some β
  set R3 := R.filter fun z => ∃ t, t ≠ y ∧ (G.degree t : ℝ) < q ∧ c.col z t = some β
  have hsplit : R ⊆ R1 ∪ R2 ∪ R3 := by
    intro z hz
    obtain ⟨-, -, hb⟩ := hRmem z hz
    rw [bad, mem_union] at hb
    simp only [mem_union, R1, R2, R3, mem_filter]
    rcases hb with hm | hl
    · exact Or.inl (Or.inl ⟨hz, mem_missing.1 hm⟩)
    · simp only [mem_filter, mem_univ, true_and] at hl
      obtain ⟨t, ht, hzt⟩ := hl
      by_cases hty : t = y
      · subst hty; exact Or.inl (Or.inr ⟨hz, hzt⟩)
      · exact Or.inr ⟨hz, t, hty, (mem_lowNbrs.1 ht).2, hzt⟩
  -- R1: at most one row (LM7)
  have h1 : #R1 ≤ 1 := by
    refine Finset.card_le_one.2 fun z hz z' hz' => ?_
    by_contra hne
    simp only [R1, mem_filter] at hz hz'
    obtain ⟨γ, hγz, hβγ⟩ := hγ z hz.1
    obtain ⟨γ', hγz', hβγ'⟩ := hγ z' hz'.1
    have l1 := claimM hG hq hc2 hcm hdx (hRmem z hz.1).1 hγz hβγ hβx hz.2 hη hα
    have l2 := claimM hG hq hc2 hcm hdx (hRmem z' hz'.1).1 hγz' hβγ' hβx hz'.2 hη hα
    have hxz : x ≠ z := (c.col_adj hγz).ne
    have hxz' : x ≠ z' := (c.col_adj hγz').ne
    exact not_three_linked c hxz hxz' hne (Or.inl hα) (Or.inr hz.2) (Or.inr hz'.2) l1 l2
  -- R2: at most one row
  have h2 : #R2 ≤ 1 := by
    refine Finset.card_le_one.2 fun z hz z' hz' => ?_
    simp only [R2, mem_filter] at hz hz'
    have a1 : c.col y z = some β := by rw [c.col_symm]; exact hz.2
    have a2 : c.col y z' = some β := by rw [c.col_symm]; exact hz'.2
    exact c.col_proper a1 a2
  -- R3: fewer than 2/e rows (LM6)
  have h3 : #R3 + 1 ≤ ⌈2 / e⌉₊ := by
    have hex : ∀ z ∈ R3, ∃ t, t ≠ y ∧ (G.degree t : ℝ) < q ∧ c.col z t = some β :=
      fun z hz => (mem_filter.1 hz).2
    choose! g hg using hex
    have hR3R : ∀ z ∈ R3, z ∈ R := fun z hz => (mem_filter.1 hz).1
    have hgx : ∀ z ∈ R3, g z ≠ x := by
      intro z hz h
      obtain ⟨γ, hγz, hβγ⟩ := hγ z (hR3R z hz)
      have := (hg z hz).2.2
      rw [h, c.col_symm, hγz] at this
      exact hβγ (Option.some_injective _ this).symm
    have hginj : ∀ z ∈ R3, ∀ z' ∈ R3, g z = g z' → z = z' := by
      intro z hz z' hz' he
      have a1 : c.col (g z) z = some β := by rw [c.col_symm]; exact (hg z hz).2.2
      have a2 : c.col (g z) z' = some β := by rw [c.col_symm, he]; exact (hg z' hz').2.2
      exact c.col_proper a1 a2
    -- the sets missing(g z) ∩ A are pairwise disjoint
    have hdisj : (R3 : Set V).PairwiseDisjoint (fun z => missing c (g z) ∩ missing c x) := by
      intro z hz z' hz' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro δ h h'
      rw [mem_inter, mem_missing, mem_missing] at h h'
      have hzR := hR3R z hz
      have hzR' := hR3R z' hz'
      obtain ⟨γ, hγz, hβγ⟩ := hγ z hzR
      obtain ⟨γ', hγz', hβγ'⟩ := hγ z' hzR'
      have l1 := claimP hG hq hc2 hcm hx hdx (hRmem z hzR).1 hγz hβγ hβx (hg z hz).2.2
        (hg z hz).2.1 (hg z hz).1 h.2 h.1
      have l2 := claimP hG hq hc2 hcm hx hdx (hRmem z' hzR').1 hγz' hβγ' hβx (hg z' hz').2.2
        (hg z' hz').2.1 (hg z' hz').1 h'.2 h'.1
      exact not_three_linked c (hgx z hz).symm (hgx z' hz').symm
        (fun he => hne (hginj z hz z' hz' he)) (Or.inl h.2) (Or.inl h.1) (Or.inl h'.1) l1 l2
    have hsum : ∑ z ∈ R3, #(missing c (g z) ∩ missing c x) ≤ G.maxDegree := by
      rw [← card_biUnion hdisj]
      exact (card_le_univ _).trans (by simp)
    have hlarge : ∀ z ∈ R3, e * G.maxDegree / 2 < #(missing c (g z) ∩ missing c x) := by
      intro z hz
      have ha := abundance hcm (g z)
      have hl := low_card_missing hq hcm (hgx z hz) (hg z hz).1 (hg z hz).2.1
      have ha' : (#(missing c (g z)) : ℝ) + 1 ≤ #(missing c (g z) ∩ missing c x) + G.degree x := by
        exact_mod_cast ha
      linarith
    have hΔ : (0 : ℝ) < G.maxDegree := by
      by_contra h; push Not at h; nlinarith
    have hlt : (#R3 : ℝ) < 2 / e := by
      rcases R3.eq_empty_or_nonempty with h0 | ⟨z0, hz0⟩
      · rw [h0, card_empty, Nat.cast_zero]; positivity
      have hs' : ((#R3 : ℝ)) * (e * G.maxDegree / 2) <
          ∑ z ∈ R3, (#(missing c (g z) ∩ missing c x) : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_lt_sum_of_nonempty ⟨z0, hz0⟩ hlarge
      have hs'' : (∑ z ∈ R3, (#(missing c (g z) ∩ missing c x) : ℝ)) ≤ G.maxDegree := by
        exact_mod_cast hsum
      rw [lt_div_iff₀ he]
      nlinarith
    have := Nat.lt_ceil.2 hlt
    omega
  calc #R ≤ #(R1 ∪ R2 ∪ R3) := card_le_card hsplit
    _ ≤ #R1 + #R2 + #R3 := (card_union_le _ _).trans (by
        have := card_union_le R1 R2; omega)
    _ ≤ 1 + ⌈2 / e⌉₊ := by omega

end Caochen

/-!
# Caochen middle range, part 6: LM9 and MID in the lower-middle regime
-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Per-row bound (LM5 + P3): `cost(z) ≤ 2 + #{β present at x : β ≠ c(xz), β ∈ bad(z)}`. -/
theorem cost_row_le (hG : IsClassTwo G) {e q : ℝ} (hq : q = (1 - e) * G.maxDegree)
    (hc2 : 2 ≤ e * G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2) (hz : z ∈ Sel c q x y) :
    cost G q z ≤ 2 + #((missing c x)ᶜ.filter fun β => c.col x z ≠ some β ∧ β ∈ bad c q z) := by
  obtain ⟨hzy, hxz, γ, -, hγ⟩ := mem_Sel.1 hz
  rw [← card_bad_of_ne hcm q hxz.ne.symm hzy]
  have hsub : bad c q z ⊆ {γ} ∪ (c.col z y).toFinset ∪
      (missing c x)ᶜ.filter fun β => c.col x z ≠ some β ∧ β ∈ bad c q z := by
    intro β hβ
    simp only [mem_union, mem_singleton, Option.mem_toFinset, Option.mem_def, mem_filter,
      mem_compl, mem_missing]
    by_cases hβγ : β = γ
    · exact Or.inl (Or.inl hβγ)
    by_cases hβx : c.IsFree x β
    · left; right
      have hb := hβ
      rw [bad, mem_union] at hb
      rcases hb with hm | hl
      · exact (sel_not_free hG hq hc2 hcm hdx hz hβx (mem_missing.1 hm)).elim
      · simp only [mem_filter, mem_univ, true_and] at hl
        obtain ⟨t, ht, hzt⟩ := hl
        by_cases hty : t = y
        · subst hty; exact hzt
        · exact (sel_low_edge hG hq hc2 hcm hx hdx hz hβx hzt (mem_lowNbrs.1 ht).2 hty).elim
    · right
      exact ⟨hβx, fun h => hβγ (by rw [hγ] at h; exact (Option.some_injective _ h).symm), hβ⟩
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le ({γ} : Finset (Fin G.maxDegree)) (c.col z y).toFinset
  have h2 : #(c.col z y).toFinset ≤ 1 := by
    rcases c.col z y with _ | δ <;> simp
  rw [card_singleton] at h1
  omega

/-- **LM9, counting part.** `Σ_{z ∈ Sel} cost(z) ≤ 3|Sel| + h (d(x) - 1)` with
`h = 1 + ⌈2/e⌉`. -/
theorem sum_cost_Sel_le (hG : IsClassTwo G) {e q : ℝ} (he : 0 < e)
    (hq : q = (1 - e) * G.maxDegree) (hc2 : 2 ≤ e * G.maxDegree)
    {c : PEC G (Fin G.maxDegree)} {x y : V} (hcm : IsColMinus c x y) (hx : (G.degree x : ℝ) < q)
    (hdx : (G.degree x : ℝ) ≤ e * G.maxDegree / 2) :
    ∑ z ∈ Sel c q x y, cost G q z ≤
      3 * #(Sel c q x y) + (1 + ⌈2 / e⌉₊) * (G.degree x - 1) := by
  classical
  set S := Sel c q x y
  set P := (missing c x)ᶜ
  set h := 1 + ⌈2 / e⌉₊
  let rel : V → Fin G.maxDegree → Prop := fun z β => c.col x z ≠ some β ∧ β ∈ bad c q z
  have hrow : ∀ z ∈ S, cost G q z ≤ 2 + #(P.filter fun β => rel z β) :=
    fun z hz => cost_row_le hG hq hc2 hcm hx hdx hz
  -- double counting
  have hdc : ∑ z ∈ S, #(P.filter fun β => rel z β) = ∑ β ∈ P, #(S.filter fun z => rel z β) := by
    simp only [card_filter]
    exact sum_comm
  -- the exceptional colour
  set E := P.filter fun β => ¬ ∃ η, c.IsFree y η ∧ η ≠ β
  have hE : #E ≤ 1 := by
    refine Finset.card_le_one.2 fun β hβ β' hβ' => ?_
    simp only [E, mem_filter, not_exists, not_and, not_not] at hβ hβ'
    obtain ⟨η, hη⟩ := hcm.exists_free_right
    exact (hβ.2 η hη).symm.trans (hβ'.2 η hη)
  have hcol : ∀ β ∈ P, #(S.filter fun z => rel z β) ≤ h + (if β ∈ E then #S else 0) := by
    intro β hβ
    by_cases hbE : β ∈ E
    · rw [if_pos hbE]; have := card_filter_le S (fun z => rel z β); omega
    · rw [if_neg hbE]
      have hη : ∃ η, c.IsFree y η ∧ η ≠ β := by
        by_contra hn; exact hbE (mem_filter.2 ⟨hβ, hn⟩)
      have hβx : ¬ c.IsFree x β := by
        intro hf; exact (mem_compl.1 hβ) (mem_missing.2 hf)
      have := multiplicity hG he hq hc2 hcm hx hdx hβx hη
      omega
  have hsumcol : ∑ β ∈ P, #(S.filter fun z => rel z β) ≤ #P * h + #S := by
    calc ∑ β ∈ P, #(S.filter fun z => rel z β)
        ≤ ∑ β ∈ P, (h + if β ∈ E then #S else 0) := sum_le_sum hcol
      _ = #P * h + ∑ β ∈ P, (if β ∈ E then #S else 0) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
      _ ≤ #P * h + #S := by
          have : ∑ β ∈ P, (if β ∈ E then #S else 0) = #E * #S := by
            rw [← sum_filter, sum_const, smul_eq_mul]
            congr 1; congr 1; ext b; simp only [mem_filter, E]; tauto
          rw [this]
          have : #E * #S ≤ 1 * #S := Nat.mul_le_mul_right _ hE
          omega
  have hP : #P = G.degree x - 1 := by
    have h1 := card_missing_left hcm
    simp only [P, card_compl, Fintype.card_fin]
    omega
  calc ∑ z ∈ S, cost G q z ≤ ∑ z ∈ S, (2 + #(P.filter fun β => rel z β)) := sum_le_sum hrow
    _ = 2 * #S + ∑ β ∈ P, #(S.filter fun z => rel z β) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, hdc]; ring
    _ ≤ 3 * #S + h * (G.degree x - 1) := by rw [hP] at hsumcol; nlinarith

/-- Arithmetic of LM9: `e s² ≥ 3s + h d` once `s ≥ e d`, `e > 0`, `h ≥ 0` and
`e³ d ≥ 3e + h`. -/
theorem lm9_arith {e s d h : ℝ} (he : 0 < e) (hh : 0 ≤ h) (hd : 0 ≤ d) (hs : e * d ≤ s)
    (hk : 3 * e + h ≤ e ^ 3 * d) : 3 * s + h * d ≤ e * s ^ 2 := by
  have hed : 0 ≤ e * d := mul_nonneg he.le hd
  have h3 : 3 ≤ e * (e * d) := by
    have : 3 * e ≤ e ^ 3 * d := by linarith
    have h' : e * 3 ≤ e * (e * (e * d)) := by nlinarith
    have := le_of_mul_le_mul_left h' he
    linarith
  have hes : 3 ≤ e * s := le_trans h3 (mul_le_mul_of_nonneg_left hs he.le)
  -- s (e s - 3) ≥ e d (e (e d) - 3) = d (e³ d - 3e) ≥ d h
  have step1 : e * d * (e * (e * d) - 3) ≤ s * (e * s - 3) := by
    have := mul_le_mul hs (by nlinarith : e * (e * d) - 3 ≤ e * s - 3) (by linarith) (by linarith)
    linarith
  have step2 : h * d ≤ e * d * (e * (e * d) - 3) := by nlinarith
  nlinarith

end Caochen
