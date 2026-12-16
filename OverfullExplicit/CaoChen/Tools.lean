/-
Caochen toolkit (bespoke): K1, K2 counting, KT2, KT3, KT4, K4, K5, K8a, K8b.

Part of the Cao-Chen formalisation of this project (bespoke code, Apache-2.0 compatible).
-/
import OverfullExplicit.Vendor.Toolkit2

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# Caochen toolkit, part 2 (bespoke): K1, multifan counting (K2), KT2, KT3, KT4
-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### K1: sizes of missing sets -/

/-- **K1.** For a colouring of `G - ab` with `k` colours, `|missing v| + d(v) = k + [v ∈ {a,b}]`. -/
theorem card_missing_add_degree {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (v : V) : #(missing c v) + G.degree v = k + (if v = a ∨ v = b then 1 else 0) := by
  have h1 := card_missing_add_colNbrs c v
  have h2 := hcm.card_colNbrs v
  omega

theorem card_missing_of_ne {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    {v : V} (ha : v ≠ a) (hb : v ≠ b) : #(missing c v) + G.degree v = k := by
  have := card_missing_add_degree hcm v
  rw [if_neg (by tauto)] at this
  exact this

theorem card_missing_left {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b) :
    #(missing c a) + G.degree a = k + 1 := by
  have := card_missing_add_degree hcm a
  rwa [if_pos (Or.inl rfl)] at this

theorem card_missing_right {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b) :
    #(missing c b) + G.degree b = k + 1 := by
  have := card_missing_add_degree hcm b
  rwa [if_pos (Or.inr rfl)] at this

/-! ### Elementary sets: the counting form of K2 -/

/-- Pairwise disjoint missing sets have total size at most `k`. -/
theorem sum_card_missing_le {k : ℕ} (c : PEC G (Fin k)) (S : Finset V)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ γ, c.IsFree u γ → ¬ c.IsFree v γ) :
    ∑ v ∈ S, #(missing c v) ≤ k := by
  have hdisj : (S : Set V).PairwiseDisjoint (fun v => missing c v) := by
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro γ h1 h2
    exact h u hu v hv huv γ (mem_missing.1 h1) (mem_missing.1 h2)
  rw [← Finset.card_biUnion hdisj]
  calc #(S.biUnion fun v => missing c v) ≤ #(univ : Finset (Fin k)) := card_le_univ _
    _ = k := by simp

/-- A star multifan: for the hole `z x` (`IsColMinus c z x`) and a set `W` of neighbours of `z`
whose edges to `z` carry colours missing at `x`, the sets `missing z`, `missing x`,
`missing w` (`w ∈ W`) are pairwise disjoint (K2 for the multifan `(z; x, W)`), hence
`|missing z| + |missing x| + Σ_{w ∈ W} |missing w| ≤ Δ`. -/
theorem star_multifan_elem (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {z x : V}
    (hcm : IsColMinus c z x) (W : Finset V) (hxW : x ∉ W)
    (hW : ∀ w ∈ W, ∃ γ, c.col z w = some γ ∧ c.IsFree x γ) :
    ∀ u ∈ insert z (insert x W), ∀ v ∈ insert z (insert x W), u ≠ v → ∀ γ,
      c.IsFree u γ → ¬ c.IsFree v γ := by
  classical
  -- enumerate W
  set l := W.toList with hl
  have hnd : l.Nodup := W.nodup_toList
  let y : ℕ → V := fun i => if i = 0 then x else l.getD (i - 1) x
  have hy0 : y 0 = x := rfl
  have hyi : ∀ i (hi : i < l.length), y (i + 1) = l[i] := by
    intro i hi
    show (if i + 1 = 0 then x else l.getD (i + 1 - 1) x) = l[i]
    simp [List.getElem?_eq_getElem hi]
  have hmemW : ∀ i (hi : i < l.length), l[i] ∈ W := fun i hi => by
    rw [← Finset.mem_toList]; exact List.getElem_mem hi
  have hzW : ∀ w ∈ W, w ≠ z := fun w hw h => by
    obtain ⟨γ, hγ, -⟩ := hW w hw
    rw [h, c.col_self] at hγ
    cases hγ
  have hF : IsMultifan c z (l.length + 1) y := by
    refine ⟨Nat.succ_pos _, hcm.uncol, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hcm.adj
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [hyi j (by omega)]
        obtain ⟨γ, hγ, -⟩ := hW _ (hmemW j (by omega))
        exact c.col_adj hγ
    · intro i hi j hj hij
      rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rfl
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [hy0, hyi j' (by omega)] at hij
        exact absurd (hij ▸ hmemW j' (by omega)) hxW
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [hy0, hyi i' (by omega)] at hij
        exact absurd (hij ▸ hmemW i' (by omega)) hxW
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [hyi i' (by omega), hyi j' (by omega)] at hij
        have := (List.Nodup.getElem_inj_iff hnd).1 hij
        omega
    · intro i hi0 hi
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      refine ⟨0, hi0, ?_⟩
      rw [hyi i' (by omega), hy0]
      exact hW _ (hmemW i' (by omega))
  obtain ⟨hA, hA', -⟩ := multifan_elementary hG _ c z y (by rw [hy0]; exact hcm) hF
  -- the vertex set
  have himg : W = (range l.length).image (fun i => y (i + 1)) := by
    ext w
    simp only [mem_image, mem_range]
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hw)
      exact ⟨i, hi, hyi i hi⟩
    · rintro ⟨i, hi, rfl⟩
      rw [hyi i hi]; exact hmemW i hi
  let S : Finset V := insert z (insert x W)
  have hxz : x ≠ z := hcm.adj.ne.symm
  have hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ γ, c.IsFree u γ → ¬ c.IsFree v γ := by
    -- every vertex of S is `z` or some `y i`
    have hidx : ∀ u ∈ S, u = z ∨ ∃ i < l.length + 1, y i = u := by
      intro u hu
      simp only [S, mem_insert] at hu
      rcases hu with rfl | rfl | hu
      · exact Or.inl rfl
      · exact Or.inr ⟨0, by omega, rfl⟩
      · rw [himg] at hu
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
        exact Or.inr ⟨i + 1, by simp at hi; omega, rfl⟩
    intro u hu v hv huv γ h1 h2
    rcases hidx u hu with rfl | ⟨i, hi, rfl⟩ <;> rcases hidx v hv with rfl | ⟨j, hj, rfl⟩
    · exact huv rfl
    · exact hA j hj γ h1 h2
    · exact hA i hi γ h2 h1
    · exact hA' i hi j hj (fun h => huv (h ▸ rfl)) γ h1 h2
  exact hS

theorem star_multifan_bound (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {z x : V}
    (hcm : IsColMinus c z x) (W : Finset V) (hxW : x ∉ W)
    (hW : ∀ w ∈ W, ∃ γ, c.col z w = some γ ∧ c.IsFree x γ) :
    #(missing c z) + #(missing c x) + ∑ w ∈ W, #(missing c w) ≤ G.maxDegree := by
  have hb := sum_card_missing_le c _ (star_multifan_elem hG hcm W hxW hW)
  have hxz : x ≠ z := hcm.adj.ne.symm
  have hzW : z ∉ W := fun h => by
    obtain ⟨γ, hγ, -⟩ := hW z h
    rw [c.col_self] at hγ; cases hγ
  have hzx : z ∉ insert x W := by
    simp only [mem_insert, not_or]; exact ⟨hxz.symm, hzW⟩
  rw [Finset.sum_insert hzx, Finset.sum_insert hxW] at hb
  omega

/-- K2, special case `p = 0`: the two ends of the hole have disjoint missing sets. -/
theorem hole_disjoint (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {γ : Fin G.maxDegree} (ha : c.IsFree a γ) (hb : c.IsFree b γ) :
    False := by
  have hF : IsMultifan c a 1 (fun _ => b) :=
    ⟨Nat.one_pos, hcm.uncol, fun _ _ => hcm.adj, fun i hi j hj _ => by omega,
      fun i hi hi' => by omega⟩
  exact (multifan_elementary hG 1 c a (fun _ => b) hcm hF).1 0 Nat.one_pos γ ha hb

/-- K2, linkage for `p = 0`: `x` and `y` are `(α, η)`-linked. -/
theorem hole_linked (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {α η : Fin G.maxDegree} (ha : c.IsFree a α) (hb : c.IsFree b η) :
    (c.kempeGraph α η).Reachable a b := by
  have hF : IsMultifan c a 1 (fun _ => b) :=
    ⟨Nat.one_pos, hcm.uncol, fun _ _ => hcm.adj, fun i hi j hj _ => by omega,
      fun i hi hi' => by omega⟩
  exact (multifan_elementary hG 1 c a (fun _ => b) hcm hF).2.2 0 Nat.one_pos α η ha hb

/-! ### KT4: colour-set compatibility -/

/-- `c` and `c'` agree off the colour set `T`: every edge has colour `γ ∉ T` in `c` iff it
has colour `γ` in `c'`. -/
def AgreeOff {C : Type*} (T : Finset C) (c c' : PEC G C) : Prop :=
  ∀ u v γ, γ ∉ T → (c.col u v = some γ ↔ c'.col u v = some γ)

namespace AgreeOff

variable {C : Type*} [DecidableEq C] {T T' : Finset C} {c c' c'' : PEC G C}

theorem refl (T : Finset C) (c : PEC G C) : AgreeOff T c c := fun _ _ _ _ => Iff.rfl

theorem trans (h : AgreeOff T c c') (h' : AgreeOff T c' c'') : AgreeOff T c c'' :=
  fun u v γ hγ => (h u v γ hγ).trans (h' u v γ hγ)

theorem mono (h : AgreeOff T c c') (hT : T ⊆ T') : AgreeOff T' c c' :=
  fun u v γ hγ => h u v γ (fun h' => hγ (hT h'))

/-- A sufficient criterion: wherever the two colourings differ, both colours lie in `T`. -/
theorem of_diff (hd : ∀ u v, c.col u v ≠ c'.col u v →
    (∀ γ, c.col u v = some γ → γ ∈ T) ∧ (∀ γ, c'.col u v = some γ → γ ∈ T)) :
    AgreeOff T c c' := by
  intro u v γ hγ
  by_cases he : c.col u v = c'.col u v
  · rw [he]
  · constructor
    · intro h1; exact absurd ((hd u v he).1 γ h1) hγ
    · intro h2; exact absurd ((hd u v he).2 γ h2) hγ

theorem isFree_iff (h : AgreeOff T c c') {γ : C} (hγ : γ ∉ T) (v : V) :
    c.IsFree v γ ↔ c'.IsFree v γ := by
  constructor
  · intro hv u hu; exact hv u ((h v u γ hγ).2 hu)
  · intro hv u hu; exact hv u ((h v u γ hγ).1 hu)

/-- **KT4.** Agreeing colourings have the same `(a,b)`-subgraphs for `a, b ∉ T`. -/
theorem kempeGraph_eq (h : AgreeOff T c c') {a b : C} (ha : a ∉ T) (hb : b ∉ T) :
    c.kempeGraph a b = c'.kempeGraph a b := by
  ext u v
  simp only [kempeGraph_adj, h u v a ha, h u v b hb]

end AgreeOff

/-! ### Kempe swaps change only the two swapped colours (basis of KT2) -/

variable {C : Type*} [DecidableEq C]

theorem kempeSwap_col_cases (c : PEC G C) (a b : C) (w u v : V) :
    (c.kempeSwap a b w).col u v = c.col u v ∨
      (c.kempeSwap a b w).col u v = (c.col u v).map (Equiv.swap a b) := by
  simp only [kempeSwap_col, kempeSwapFun]
  split_ifs <;> simp

theorem agreeOff_kempeSwap (c : PEC G C) (a b : C) (w : V) :
    AgreeOff {a, b} c (c.kempeSwap a b w) := by
  refine AgreeOff.of_diff fun u v hne => ?_
  rcases kempeSwap_col_cases c a b w u v with h | h
  · exact absurd h.symm hne
  · rw [h]
    rcases hc : c.col u v with _ | γ
    · simp
    · by_cases hγ : γ = a ∨ γ = b
      · refine ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩
        · cases hδ; simp only [mem_insert, mem_singleton]; exact hγ
        · simp only [Option.map_some, Option.some.injEq] at hδ
          subst hδ
          rcases hγ with rfl | rfl <;> simp
      · exfalso
        apply hne
        rw [h, hc]
        simp only [Option.map_some, Option.some.injEq]
        push Not at hγ
        exact (Equiv.swap_apply_of_ne_of_ne hγ.1 hγ.2).symm

/-- The same swap applied to two colourings that agree off `T` (with `a, b ∉ T`) gives
colourings that still agree off `T`. -/
theorem AgreeOff.kempeSwap {T : Finset C} {c c' : PEC G C} (h : AgreeOff T c c') {a b : C}
    (ha : a ∉ T) (hb : b ∉ T) (w : V) : AgreeOff T (c.kempeSwap a b w) (c'.kempeSwap a b w) := by
  have hK := h.kempeGraph_eq ha hb
  intro u v γ hγ
  simp only [kempeSwap_col, kempeSwapFun]
  by_cases hr : (c'.kempeGraph a b).Reachable w u ∧ (c'.kempeGraph a b).Reachable w v
  swap
  · rw [if_neg (by rw [hK]; exact hr), if_neg hr]
    exact h u v γ hγ
  rw [if_pos (by rw [hK]; exact hr), if_pos hr]
  rcases h1 : c.col u v with _ | δ <;> rcases h2 : c'.col u v with _ | δ'
  · simp
  · simp only [Option.map_none, Option.map_some, reduceCtorEq, false_iff,
      Option.some.injEq]
    intro he
    have hδ' : δ' ∉ T := by
      intro hT; apply hγ; rw [← he]
      by_cases hda : δ' = a
      · subst hda; exact absurd hT ha
      by_cases hdb : δ' = b
      · subst hdb; exact absurd hT hb
      rw [Equiv.swap_apply_of_ne_of_ne hda hdb]; exact hT
    have := (h u v δ' hδ').2 h2
    rw [h1] at this; cases this
  · simp only [Option.map_none, Option.map_some, reduceCtorEq, iff_false,
      Option.some.injEq]
    intro he
    have hδ : δ ∉ T := by
      intro hT; apply hγ; rw [← he]
      by_cases hda : δ = a
      · subst hda; exact absurd hT ha
      by_cases hdb : δ = b
      · subst hdb; exact absurd hT hb
      rw [Equiv.swap_apply_of_ne_of_ne hda hdb]; exact hT
    have := (h u v δ hδ).1 h1
    rw [h2] at this; cases this
  · simp only [Option.map_some, Option.some.injEq]
    -- swap γ' := swap a b γ, then compare
    have hγ' : Equiv.swap a b γ ∉ T := by
      intro hT
      by_cases hga : γ = a
      · subst hga; rw [Equiv.swap_apply_left] at hT; exact hb hT
      by_cases hgb : γ = b
      · subst hgb; rw [Equiv.swap_apply_right] at hT; exact ha hT
      rw [Equiv.swap_apply_of_ne_of_ne hga hgb] at hT; exact hγ hT
    have key := h u v (Equiv.swap a b γ) hγ'
    rw [h1, h2] at key
    simp only [Option.some.injEq] at key
    have e1 : ∀ ε, (Equiv.swap a b ε = γ ↔ ε = Equiv.swap a b γ) := by
      intro ε; constructor
      · rintro rfl; simp
      · rintro rfl; simp
    rw [e1, e1]; exact key

end Caochen

/-!
# Caochen toolkit, part 3 (bespoke): K4 (hole shift), KT3, K5 (bad colours, cost, rows),
K8a (one payment), K8b (AM-HM)
-/

namespace Caochen

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset Overfull

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### K4 (T1): moving the hole -/

/-- **K4 (hole shift).** If `c` colours `G - xy`, `c(xz) = γ` and `γ` is missing at `y`, then
recolouring `xy` with `γ` and uncolouring `xz` gives a colouring `ψ` of `G - xz` that agrees
with `c` off `{γ}`; `x` keeps its missing set, `y` loses `γ`, `z` gains `γ`, all other vertices
keep their missing sets. -/
theorem hole_shift {k : ℕ} {c : PEC G (Fin k)} {x y z : V} (hcm : IsColMinus c x y)
    {γ : Fin k} (hxz : c.col x z = some γ) (hy : c.IsFree y γ) (hyz : y ≠ z) :
    ∃ ψ : PEC G (Fin k), IsColMinus ψ x z ∧ ψ.col x y = some γ ∧ AgreeOff {γ} c ψ ∧
      (∀ μ, ψ.IsFree x μ ↔ c.IsFree x μ) ∧ ψ.IsFree z γ ∧
      (∀ w, w ≠ x → w ≠ y → w ≠ z → ∀ μ, ψ.IsFree w μ ↔ c.IsFree w μ) := by
  obtain ⟨ψ, hψ, hψy, hagree, hx, hz, hw⟩ := exists_shift hcm.symm hxz hy hyz
  refine ⟨ψ, hψ.symm, by rw [ψ.col_symm]; exact hψy, ?_, hx, hz,
    fun w h1 h2 h3 => hw w h2 h1 h3⟩
  refine AgreeOff.of_diff fun u v hne => ?_
  have hxy : x ≠ y := hcm.adj.ne
  by_cases h1 : (u = y ∧ v = x) ∨ (u = x ∧ v = y)
  · have hc : c.col u v = none := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [c.col_symm]; exact hcm.uncol
      · exact hcm.uncol
    have hp : ψ.col u v = some γ := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hψy
      · rw [ψ.col_symm]; exact hψy
    rw [hc, hp]; simp
  by_cases h2 : (u = x ∧ v = z) ∨ (u = z ∧ v = x)
  · have hc : c.col u v = some γ := by
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxz
      · rw [c.col_symm]; exact hxz
    have hp : ψ.col u v = none := by
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hψ.symm.uncol
      · rw [ψ.col_symm]; exact hψ.symm.uncol
    rw [hc, hp]; simp
  exact absurd (hagree u v h1 h2) hne.symm

/-! ### KT3: switch all components but one -/

/-- `kempeSwapCompl` changes only the colours `a, b`. -/
theorem agreeOff_kempeSwapCompl {k : ℕ} (c : PEC G (Fin k)) (a b : Fin k) (w : V) :
    AgreeOff {a, b} c (kempeSwapCompl c a b w) := by
  refine AgreeOff.of_diff fun u v hne => ?_
  by_cases hr : (c.kempeGraph a b).Reachable w u
  · exact absurd (kempeSwapCompl_col_of_reachable c a b hr v).symm hne
  rw [kempeSwapCompl_col_of_not_reachable c a b hr v] at hne ⊢
  rcases hc : c.col u v with _ | γ
  · simp [hc] at hne
  · rw [hc] at hne
    by_cases hγ : γ = a ∨ γ = b
    · refine ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩
      · cases hδ; simp only [mem_insert, mem_singleton]; exact hγ
      · simp only [Option.map_some, Option.some.injEq] at hδ
        subst hδ
        rcases hγ with rfl | rfl <;> simp
    · exfalso
      apply hne
      push Not at hγ
      simp [Equiv.swap_apply_of_ne_of_ne hγ.1 hγ.2]

/-- **KT3.** After switching `a, b` on every `(a,b)`-chain except `P_x(a,b)`, a vertex off
`P_x(a,b)` that missed `b` now misses `a`. -/
theorem kempeSwapCompl_isFree_swap {k : ℕ} (c : PEC G (Fin k)) {a b : Fin k} {x v : V}
    (hv : ¬ (c.kempeGraph a b).Reachable x v) (hb : c.IsFree v b) :
    (kempeSwapCompl c a b x).IsFree v a := by
  rw [kempeSwapCompl_isFree_of_not_reachable c a b hv, Equiv.swap_apply_left]
  exact hb

/-! ### K5: low vertices, cost, bad colours, rows -/

/-- The low neighbours of `v`: neighbours of degree `< q`. -/
noncomputable def lowNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w => (G.degree w : ℝ) < q

/-- `cost(v) = Δ - d(v) + l(v)`. -/
noncomputable def cost (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (v : V) : ℕ :=
  G.maxDegree - G.degree v + #(lowNbrs G q v)

/-- The bad colours at `z`: missing colours, and colours of edges from `z` to low
neighbours (the uncoloured hole edge contributes nothing). -/
noncomputable def bad {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (z : V) : Finset (Fin k) :=
  missing c z ∪ univ.filter fun γ => ∃ t ∈ lowNbrs G q z, c.col z t = some γ

/-- The selected rows `Sel(x,y)`: neighbours `z ≠ y` of `x` with `c(xz) ∈ bad(y)`. -/
noncomputable def Sel {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (x y : V) : Finset V :=
  ((G.neighborFinset x).erase y).filter fun z => ∃ γ ∈ bad c q y, c.col x z = some γ

theorem mem_lowNbrs {q : ℝ} {v w : V} :
    w ∈ lowNbrs G q v ↔ G.Adj v w ∧ (G.degree w : ℝ) < q := by
  simp [lowNbrs]

/-- Colours of edges to a set of vertices are counted by the coloured edges. -/
theorem card_edgeColours {k : ℕ} (c : PEC G (Fin k)) (z : V) (L : Finset V) :
    #(univ.filter fun γ => ∃ t ∈ L, c.col z t = some γ) =
      #(L.filter fun t => c.col z t ≠ none) := by
  symm
  refine Finset.card_bij (fun t ht => (c.col z t).get
    (Option.isSome_iff_ne_none.2 (mem_filter.1 ht).2)) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨t, (mem_filter.1 ht).1, by simp⟩
  · intro t1 h1 t2 h2 he
    have e1 : c.col z t1 = some ((c.col z t1).get
      (Option.isSome_iff_ne_none.2 (mem_filter.1 h1).2)) := by simp
    have e2 : c.col z t2 = some ((c.col z t2).get
      (Option.isSome_iff_ne_none.2 (mem_filter.1 h2).2)) := by simp
    rw [he] at e1
    exact c.col_proper e1 e2
  · intro γ hγ
    simp only [mem_filter, mem_univ, true_and] at hγ
    obtain ⟨t, ht, hct⟩ := hγ
    refine ⟨t, mem_filter.2 ⟨ht, by rw [hct]; simp⟩, by simp [hct]⟩

theorem card_bad_eq {k : ℕ} (c : PEC G (Fin k)) (q : ℝ) (z : V) :
    #(bad c q z) = #(missing c z) + #((lowNbrs G q z).filter fun t => c.col z t ≠ none) := by
  rw [bad, card_union_of_disjoint, card_edgeColours]
  rw [Finset.disjoint_left]
  intro γ h1 h2
  simp only [mem_filter, mem_univ, true_and] at h2
  obtain ⟨t, -, ht⟩ := h2
  exact (mem_missing.1 h1) t ht

/-- **P3**, vertex outside the hole: `|bad(z)| = cost(z)`. -/
theorem card_bad_of_ne {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
    (q : ℝ) {z : V} (ha : z ≠ a) (hb : z ≠ b) : #(bad c q z) = cost G q z := by
  rw [card_bad_eq, cost]
  have h1 := card_missing_of_ne hcm ha hb
  have hf : (lowNbrs G q z).filter (fun t => c.col z t ≠ none) = lowNbrs G q z := by
    apply Finset.filter_true_of_mem
    intro t ht
    refine hcm.total z t (mem_lowNbrs.1 ht).1 ?_
    intro he
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, -⟩
    · exact ha h
    · exact hb h
  rw [hf]
  omega

/-- **P3**, hole endpoint `b` whose partner `a` is low: `|bad(b)| = cost(b)`. -/
theorem card_bad_right {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
    (q : ℝ) (ha : (G.degree a : ℝ) < q) : #(bad c q b) = cost G q b := by
  rw [card_bad_eq, cost]
  have h1 := card_missing_right hcm
  have hab : a ≠ b := hcm.adj.ne
  have hf : (lowNbrs G q b).filter (fun t => c.col b t ≠ none) = (lowNbrs G q b).erase a := by
    ext t
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨ht, hne⟩
      refine ⟨fun h => ?_, ht⟩
      subst h; exact hne (by rw [c.col_symm]; exact hcm.uncol)
    · rintro ⟨hta, ht⟩
      refine ⟨ht, hcm.total b t (mem_lowNbrs.1 ht).1 ?_⟩
      intro he
      rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨-, h⟩
      · exact hab h.symm
      · exact hta h
  have hmem : a ∈ lowNbrs G q b := mem_lowNbrs.2 ⟨hcm.adj.symm, ha⟩
  rw [hf, card_erase_of_mem hmem]
  have := card_pos.2 ⟨a, hmem⟩
  have hd := G.degree_le_maxDegree b
  omega

/-- **K5**: `|Sel(x,y)| + |bad(y) ∩ missing(x)| = |bad(y)|`. -/
theorem card_Sel_add {k : ℕ} {c : PEC G (Fin k)} {x y : V} (hcm : IsColMinus c x y) (q : ℝ) :
    #(Sel c q x y) + #(bad c q y ∩ missing c x) = #(bad c q y) := by
  have hsplit : #(bad c q y ∩ missing c x) + #(bad c q y \ missing c x) = #(bad c q y) := by
    rw [add_comm]; exact card_sdiff_add_card_inter _ _
  suffices h : #(Sel c q x y) = #(bad c q y \ missing c x) by omega
  have hsome : ∀ z ∈ Sel c q x y, (c.col x z).isSome := by
    intro z hz
    simp only [Sel, mem_filter] at hz
    obtain ⟨γ, -, hγ⟩ := hz.2
    simp [hγ]
  refine Finset.card_bij (fun z hz => (c.col x z).get (hsome z hz)) ?_ ?_ ?_
  · intro z hz
    have hz' := hz
    simp only [Sel, mem_filter] at hz'
    obtain ⟨γ, hγb, hγ⟩ := hz'.2
    have : (c.col x z).get (hsome z hz) = γ := by simp [hγ]
    rw [this, mem_sdiff, mem_missing]
    exact ⟨hγb, fun hf => hf z hγ⟩
  · intro z1 h1 z2 h2 he
    have e1 : c.col x z1 = some ((c.col x z1).get (hsome z1 h1)) := by simp
    have e2 : c.col x z2 = some ((c.col x z2).get (hsome z2 h2)) := by simp
    rw [he] at e1
    exact c.col_proper e1 e2
  · intro γ hγ
    rw [mem_sdiff, mem_missing] at hγ
    obtain ⟨hb, hx⟩ := hγ
    unfold PEC.IsFree at hx; push Not at hx
    obtain ⟨z, hz⟩ := hx
    have hzy : z ≠ y := by
      rintro rfl; rw [hcm.uncol] at hz; cases hz
    refine ⟨z, ?_, by simp [hz]⟩
    simp only [Sel, mem_filter, mem_erase, mem_neighborFinset]
    exact ⟨⟨hzy, c.col_adj hz⟩, γ, hb, hz⟩

/-! ### K8a, K8b: payments -/

end Caochen
