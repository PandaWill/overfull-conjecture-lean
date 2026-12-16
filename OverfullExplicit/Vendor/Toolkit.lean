/-
Caochen toolkit, part 1: partial edge colourings, Kempe chains, multifans, Vizing adjacency
lemma, Kierstead paths on four vertices, Kempe switching tools.

Attribution. This file is copied from Apache-2.0 licensed code by Juan Pablo Traverso Gianini
(Copyright (c) 2026), adapted to Lean v4.33.1 (module system headers removed, renamed Mathlib
lemmas fixed, files concatenated):
* github.com/jtraverso/vizing, commit 33b2de836095cf92bc1dec33b6f8787e4036bbc6,
  files LeanPool/Vizing/Basic, Endpoints, Kempe, Fan, Step, Main;
* github.com/jtraverso/overfull-critical-graphs, commit b85da9ac66e0fb8b9873a8bea0c057f78c9d186c,
  files Overfull/Basic, Multifan, VAL, Linkage, Kierstead, Shift, Kierstead4, KempeTools.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Modifications (c) 2026 PandaWill, also under Apache-2.0.
-/
import OverfullExplicit.Vendor.Vizing

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

-- The LeanPool.Vizing development (jt-vizing sources, lines 20-1010 of the original concatenation) is
-- kept once, in OverfullExplicit/Vendor/Vizing.lean, and imported above.

-- ===== source: jt-overfull-critical-graphs/Overfull/Basic.lean =====
/-
-/

/-!
# Critical graphs, colourings of `G − e`, missing colours

Built on the partial edge colourings `PEC` of the registered Vizing entry.

* `IsClassTwo G`: `G` has no proper edge colouring with `Δ(G)` colours.
* `IsDeltaCritical G`: `G` is connected, of class two, and `G − e` is `Δ(G)`-edge-colourable
  for every edge `e`.
* `IsOverfull G`: `|E(G)| > Δ(G) ⌊|V(G)|/2⌋`.
* `IsColMinus c a b`: the partial colouring `c` colours every edge of `G` except `ab`.
* `missing c v`: the colours missing (free) at `v`; `Elementary c X`: missing sets pairwise
  disjoint on `X`.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `G` is of class two: no proper edge colouring with `Δ(G)` colours. -/
def IsClassTwo (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ¬ G.lineGraph.Colorable G.maxDegree

theorem not_total_of_classTwo (h : IsClassTwo G) (c : PEC G (Fin G.maxDegree)) :
    ¬ ∀ u v, G.Adj u v → c.col u v ≠ none :=
  fun htot => h ⟨c.lineGraphColoring htot⟩

/-- `c` colours every edge of `G` except `ab`. -/
structure IsColMinus {k : ℕ} (c : PEC G (Fin k)) (a b : V) : Prop where
  adj : G.Adj a b
  uncol : c.col a b = none
  total : ∀ u v, G.Adj u v → s(u, v) ≠ s(a, b) → c.col u v ≠ none

/-- The colours missing at `v`. -/
noncomputable def missing {k : ℕ} (c : PEC G (Fin k)) (v : V) : Finset (Fin k) :=
  by classical exact univ.filter fun γ => c.IsFree v γ

theorem mem_missing {k : ℕ} {c : PEC G (Fin k)} {v : V} {γ : Fin k} :
    γ ∈ missing c v ↔ c.IsFree v γ := by
  classical
  simp [missing]

/-- `X` is elementary for `c`: the missing sets of distinct vertices of `X` are disjoint. -/
def Elementary {k : ℕ} (c : PEC G (Fin k)) (X : Set V) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ∀ γ, c.IsFree u γ → ¬ c.IsFree v γ

/-- A colouring of `G − ab` from a colouring of the line graph of `G − ab`. -/
theorem exists_colMinus_of_colorable {a b : V} (hab : G.Adj a b) {k : ℕ}
    (hcol : (G.deleteEdges {s(a, b)}).lineGraph.Colorable k) :
    ∃ c : PEC G (Fin k), IsColMinus c a b := by
  classical
  obtain ⟨C⟩ := hcol
  have hmem : ∀ {u v}, G.Adj u v → s(u, v) ≠ s(a, b) →
      s(u, v) ∈ (G.deleteEdges {s(a, b)}).edgeSet := fun huv hne => by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨huv, hne⟩
  let col : V → V → Option (Fin k) := fun u v =>
    if h : G.Adj u v ∧ s(u, v) ≠ s(a, b) then some (C ⟨s(u, v), hmem h.1 h.2⟩) else none
  have hcol_symm : ∀ u v, col u v = col v u := by
    intro u v
    simp only [col]
    by_cases h : G.Adj u v ∧ s(u, v) ≠ s(a, b)
    · have h' : G.Adj v u ∧ s(v, u) ≠ s(a, b) := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
      rw [dif_pos h, dif_pos h']
      congr 2
      exact Subtype.ext Sym2.eq_swap
    · have h' : ¬ (G.Adj v u ∧ s(v, u) ≠ s(a, b)) := fun h' =>
        h ⟨h'.1.symm, by rw [Sym2.eq_swap]; exact h'.2⟩
      rw [dif_neg h, dif_neg h']
  refine ⟨⟨col, hcol_symm, fun {u v γ} h => ?_, fun {u v w γ} h1 h2 => ?_⟩, ⟨hab, ?_, ?_⟩⟩
  · simp only [col] at h
    split_ifs at h with hh
    exact hh.1
  · simp only [col] at h1 h2
    split_ifs at h1 h2 with hv hw
    by_contra hne
    have hadj : (G.deleteEdges {s(a, b)}).lineGraph.Adj ⟨s(u, v), hmem hv.1 hv.2⟩
        ⟨s(u, w), hmem hw.1 hw.2⟩ := by
      rw [lineGraph_adj_iff_exists]
      refine ⟨fun h => hne ?_, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨-, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    exact C.valid hadj (Option.some_injective _ (h1.trans h2.symm))
  · show col a b = none
    simp only [col]
    rw [dif_neg (fun h => h.2 rfl)]
  · intro u v huv hne
    show col u v ≠ none
    simp only [col]
    rw [dif_pos ⟨huv, hne⟩]
    exact Option.some_ne_none _

end Overfull
-- ===== source: jt-overfull-critical-graphs/Overfull/Multifan.lean =====
/-
-/

/-!
# Multifans (Stiebitz–Scheide–Toft–Favrholdt, Theorem 2.1; CCJS Lemma 2.2)

Let `G` be of class two and `c` a colouring of `G − x y₀` with `Δ(G)` colours. A *multifan* at
`x` is a sequence `y₀, y₁, …, y_{L−1}` of distinct neighbours of `x` such that the colour of
every edge `x yᵢ`, `i ≥ 1`, is missing at some earlier `yⱼ` (`IsMultifan`).

`multifan_elementary`: the vertices `x, y₀, …, y_{L−1}` are elementary (no colour is missing at
two of them), and for every colour `α` missing at `x` and `β` missing at `yᵢ`, the vertices `x`
and `yᵢ` lie in the same `(α, β)`-Kempe component.

Proof (simultaneous induction on `L`): a colour missing at `x` and at some `yᵢ` lets the edge
`x y₀` be coloured after rotating the linear fan from `y₀` to `yᵢ` (`fan_rotate` of the Vizing
entry), contradicting class two; a colour missing at two fan vertices, or a failure of linkage,
is reduced to the first case by a Kempe swap on the component of the later vertex.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A multifan at `x` with respect to the uncoloured edge `x y₀`, of length `L`. -/
structure IsMultifan {k : ℕ} (c : PEC G (Fin k)) (x : V) (L : ℕ) (y : ℕ → V) : Prop where
  pos : 0 < L
  uncol : c.col x (y 0) = none
  adj : ∀ i < L, G.Adj x (y i)
  inj : ∀ i < L, ∀ j < L, y i = y j → i = j
  step : ∀ i, 0 < i → i < L → ∃ j < i, ∃ γ, c.col x (y i) = some γ ∧ c.IsFree (y j) γ

theorem IsMultifan.prefix {k : ℕ} {c : PEC G (Fin k)} {x : V} {L m : ℕ} {y : ℕ → V}
    (hF : IsMultifan c x L y) (hm : m ≤ L) (hm0 : 0 < m) : IsMultifan c x m y :=
  ⟨hm0, hF.uncol, fun i hi => hF.adj i (by omega),
    fun i hi j hj h => hF.inj i (by omega) j (by omega) h,
    fun i hi hi' => hF.step i hi (by omega)⟩

/-- Every vertex of a multifan is joined to a linear (Vizing) fan from `y₀`. -/
theorem IsMultifan.exists_linear {k : ℕ} {c : PEC G (Fin k)} {x : V} {L : ℕ} {y : ℕ → V}
    (hF : IsMultifan c x L y) :
    ∀ q < L, ∃ n f, c.IsFan x (y 0) n f ∧ f n = y q ∧ ∀ i ≤ n, ∃ j ≤ q, f i = y j := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · refine ⟨0, fun _ => y 0, ⟨rfl, hF.uncol, fun i _ => hF.adj 0 hF.pos, ?_, ?_⟩, rfl,
        fun i _ => ⟨0, le_rfl, rfl⟩⟩
      · intro i hi j hj _
        omega
      · intro i hi
        omega
    · obtain ⟨j, hjq, γ, hγ, hfree⟩ := hF.step q hq0 hq
      obtain ⟨n, f, hfan, hfn, hmem⟩ := ih j hjq (by omega)
      refine ⟨n + 1, fun i => if i ≤ n then f i else y q, ⟨?_, hfan.uncoloured, ?_, ?_, ?_⟩,
        by simp, ?_⟩
      · simp [hfan.start]
      · intro i hi
        by_cases h : i ≤ n
        · simp only [h, if_true]
          exact hfan.adj i h
        · simp only [h, if_false]
          exact hF.adj q hq
      · intro i hi i' hi' h
        by_cases h1 : i ≤ n <;> by_cases h2 : i' ≤ n <;> simp only [h1, h2, if_true, if_false] at h
        · exact hfan.inj i h1 i' h2 h
        · obtain ⟨j', hj', hfj⟩ := hmem i h1
          rw [hfj] at h
          have := hF.inj j' (by omega) q hq h
          omega
        · obtain ⟨j', hj', hfj⟩ := hmem i' h2
          rw [hfj] at h
          have := hF.inj q hq j' (by omega) h
          omega
        · omega
      · intro i hi
        by_cases h : i + 1 ≤ n
        · obtain ⟨δ, hδ, hδf⟩ := hfan.step i (by omega)
          refine ⟨δ, ?_, ?_⟩
          · simp only [h, if_true]
            exact hδ
          · simp only [show i ≤ n by omega, if_true]
            exact hδf
        · have hin : i = n := by omega
          subst hin
          refine ⟨γ, ?_, ?_⟩
          · simp only [h, if_false]
            exact hγ
          · simp only [le_refl, if_true, hfn]
            exact hfree
      · intro i hi
        by_cases h : i ≤ n
        · obtain ⟨j', hj', hfj⟩ := hmem i h
          exact ⟨j', by omega, by simp only [h, if_true]; exact hfj⟩
        · exact ⟨q, le_rfl, by simp [h]⟩

/-- **Rotation.** In a class-two graph, no colour is missing both at `x` and at a vertex of a
multifan at `x`. -/
theorem IsMultifan.not_common_x (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x : V}
    {L : ℕ} {y : ℕ → V} (hcm : IsColMinus c x (y 0)) (hF : IsMultifan c x L y) {q : ℕ}
    (hq : q < L) {γ : Fin G.maxDegree} (hx : c.IsFree x γ) (hy : c.IsFree (y q) γ) : False := by
  obtain ⟨n, f, hfan, hfn, -⟩ := hF.exists_linear q hq
  obtain ⟨c', hext, hcol⟩ := fan_rotate x (y 0) f n c γ hfan hx (hfn ▸ hy)
  refine not_total_of_classTwo hG c' fun u v huv => ?_
  by_cases h : s(u, v) = s(x, y 0)
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcol
    · rw [c'.col_symm]
      exact hcol
  · exact hext u v (hcm.total u v huv h)

/-- At an endpoint of the uncoloured edge some colour is missing. -/
theorem IsColMinus.exists_free_left {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) : ∃ γ, c.IsFree a γ := by
  classical
  by_contra hcon
  push Not at hcon
  simp only [IsFree, not_forall, not_not] at hcon
  choose g hg using hcon
  have hmem : ∀ γ ∈ (univ : Finset (Fin G.maxDegree)), g γ ∈ (G.neighborFinset a).erase b := by
    intro γ _
    refine mem_erase.2 ⟨fun h => ?_, (mem_neighborFinset _ _ _).2 (c.col_adj (hg γ))⟩
    have := hg γ
    rw [h, hcm.uncol] at this
    simp at this
  have hinj : Set.InjOn g (univ : Finset (Fin G.maxDegree)) := by
    intro γ₁ _ γ₂ _ h
    exact Option.some_injective _ (by rw [← hg γ₁, ← hg γ₂, h])
  have hcard := card_le_card_of_injOn g hmem hinj
  rw [card_univ, Fintype.card_fin, card_erase_of_mem ((mem_neighborFinset _ _ _).2 hcm.adj),
    card_neighborFinset_eq_degree] at hcard
  have := G.degree_le_maxDegree a
  have : 0 < G.degree a := G.degree_pos_iff_exists_adj a |>.2 ⟨b, hcm.adj⟩
  omega

/-! ### Kempe swaps preserve multifans -/

theorem kempeSwap_isColMinus {c : PEC G (Fin G.maxDegree)} {x z : V} {α β : Fin G.maxDegree}
    (hcm : IsColMinus c x z) {w : V} (hxw : ¬ (c.kempeGraph α β).Reachable w x) :
    IsColMinus (c.kempeSwap α β w) x z :=
  ⟨hcm.adj, by rw [kempeSwap_col, kempeSwapFun_of_not_reachable c α β hxw z, hcm.uncol],
    fun u v huv hne => extends_kempeSwap c α β w u v (hcm.total u v huv hne)⟩

/-- Swapping `α, β` on the Kempe component of the last vertex `w = y (m − 1)` of a multifan of
length `m` keeps it a multifan, provided `x` is not in the component and the earlier vertices in
the component miss neither `α` nor `β`. -/
theorem IsMultifan.kempeSwap {c : PEC G (Fin G.maxDegree)} {x : V} {m : ℕ} {y : ℕ → V}
    (hF : IsMultifan c x m y) {α β : Fin G.maxDegree}
    (hxw : ¬ (c.kempeGraph α β).Reachable (y (m - 1)) x)
    (hprev : ∀ j < m - 1, (c.kempeGraph α β).Reachable (y (m - 1)) (y j) →
      ¬ c.IsFree (y j) α ∧ ¬ c.IsFree (y j) β) :
    IsMultifan (c.kempeSwap α β (y (m - 1))) x m y := by
  have hcolx : ∀ v, (c.kempeSwap α β (y (m - 1))).col x v = c.col x v := fun v => by
    rw [kempeSwap_col, kempeSwapFun_of_not_reachable c α β hxw v]
  refine ⟨hF.pos, by rw [hcolx]; exact hF.uncol, hF.adj, hF.inj, fun i hi0 hi => ?_⟩
  obtain ⟨j, hji, γ, hγ, hfree⟩ := hF.step i hi0 hi
  refine ⟨j, hji, γ, by rw [hcolx]; exact hγ, ?_⟩
  by_cases hr : (c.kempeGraph α β).Reachable (y (m - 1)) (y j)
  · rw [isFree_kempeSwap_of_reachable c α β hr]
    obtain ⟨hα, hβ⟩ := hprev j (by omega) hr
    have hγα : γ ≠ α := fun h => hα (h ▸ hfree)
    have hγβ : γ ≠ β := fun h => hβ (h ▸ hfree)
    rw [Equiv.swap_apply_of_ne_of_ne hγα hγβ]
    exact hfree
  · rw [isFree_kempeSwap_of_not_reachable c α β hr]
    exact hfree

/-! ### The multifan lemma -/

/-- Three distinct vertices each missing `α` or `β` are not all in one Kempe component. -/
theorem not_three_linked {k : ℕ} (c : PEC G (Fin k)) {α β : Fin k} {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : c.IsFree u α ∨ c.IsFree u β) (hv : c.IsFree v α ∨ c.IsFree v β)
    (hw : c.IsFree w α ∨ c.IsFree w β)
    (h1 : (c.kempeGraph α β).Reachable u v) (h2 : (c.kempeGraph α β).Reachable u w) : False := by
  classical
  have hd : ∀ z, (c.kempeGraph α β).degree z ≤ 2 := fun z => by
    convert c.kempe_degree_le_two α β z
  have d1 : ∀ {z}, (c.IsFree z α ∨ c.IsFree z β) → (c.kempeGraph α β).degree z ≤ 1 := by
    rintro z (h | h)
    · convert c.kempe_degree_le_one_of_isFree (Or.inl rfl) h
    · convert c.kempe_degree_le_one_of_isFree (Or.inr rfl) h
  exact no_three_endpoints hd huv huw hvw (d1 hu) (d1 hv) (d1 hw) h1 h2

/-- **The multifan lemma** (Stiebitz–Scheide–Toft–Favrholdt, Theorem 2.1; CCJS Lemma 2.2).
In a class-two graph, for a colouring `c` of `G − x y₀` with `Δ(G)` colours and a multifan
`y₀, …, y_{L−1}` at `x`: (a) no colour is missing at `x` and at a fan vertex, (a') no colour is
missing at two distinct fan vertices, and (b) for `α` missing at `x` and `β` missing at `yᵢ`,
`x` and `yᵢ` are `(α, β)`-linked. -/
theorem multifan_elementary (hG : IsClassTwo G) :
    ∀ (L : ℕ) (c : PEC G (Fin G.maxDegree)) (x : V) (y : ℕ → V), IsColMinus c x (y 0) →
      IsMultifan c x L y →
        (∀ i < L, ∀ γ, c.IsFree x γ → ¬ c.IsFree (y i) γ) ∧
        (∀ i < L, ∀ j < L, i ≠ j → ∀ γ, c.IsFree (y i) γ → ¬ c.IsFree (y j) γ) ∧
        (∀ i < L, ∀ α β, c.IsFree x α → c.IsFree (y i) β →
          (c.kempeGraph α β).Reachable x (y i)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro c x y hcm hF
    -- (a): rotation
    have hA : ∀ i < L, ∀ γ, c.IsFree x γ → ¬ c.IsFree (y i) γ :=
      fun i hi γ hx hy => hF.not_common_x hG hcm hi hx hy
    -- (a'): two fan vertices
    have hA' : ∀ i < L, ∀ j < L, i ≠ j → ∀ γ, c.IsFree (y i) γ → ¬ c.IsFree (y j) γ := by
      have key : ∀ i < L, ∀ j < i, ∀ γ, c.IsFree (y i) γ → ¬ c.IsFree (y j) γ := by
        intro i hi j hji γ hyi hyj
        obtain ⟨β, hβ⟩ := hcm.exists_free_left
        have hβγ : β ≠ γ := fun h => hA j (by omega) γ (h ▸ hβ) hyj
        -- the prefix `y₀ … y_{i−1}` is elementary and linked
        have hFi := hF.prefix (m := i) (by omega) (by omega)
        obtain ⟨hAi, hA'i, hBi⟩ := ih i hi c x y hcm hFi
        have hlink : (c.kempeGraph β γ).Reachable x (y j) := hBi j hji β γ hβ hyj
        have hxi : x ≠ y i := (hF.adj i hi).ne
        have hxj : x ≠ y j := (hF.adj j (by omega)).ne
        have hji' : y j ≠ y i := fun h => by
          have := hF.inj j (by omega) i hi h
          omega
        have hnr : ¬ (c.kempeGraph β γ).Reachable (y i) x := fun h =>
          not_three_linked c hxj hxi hji' (Or.inl hβ) (Or.inr hyj) (Or.inr hyi) hlink h.symm
        -- swap on the component of `y i`, keeping the prefix `y₀ … y_i`
        have hFi1 := hF.prefix (m := i + 1) (by omega) (by omega)
        have hsw := hFi1.kempeSwap (α := β) (β := γ) (by simpa using hnr) (by
          intro q hq hr
          simp only [Nat.add_sub_cancel] at hr hq
          refine ⟨hAi q hq β hβ, fun hqγ => ?_⟩
          by_cases hqj : q = j
          · subst hqj
            exact hnr (hr.trans hlink.symm)
          · exact hA'i q hq j hji hqj γ hqγ hyj)
        simp only [Nat.add_sub_cancel] at hsw
        have hcm' := kempeSwap_isColMinus (α := β) (β := γ) hcm (w := y i) hnr
        have hx' : (c.kempeSwap β γ (y i)).IsFree x β := by
          rw [isFree_kempeSwap_of_not_reachable c β γ (fun h => hnr h)]
          exact hβ
        have hyi' : (c.kempeSwap β γ (y i)).IsFree (y i) β := by
          rw [isFree_kempeSwap_of_reachable c β γ (Reachable.refl _), Equiv.swap_apply_left]
          exact hyi
        exact hsw.not_common_x hG hcm' (Nat.lt_succ_self i) hx' hyi'
      intro i hi j hj hij γ h1 h2
      rcases lt_or_gt_of_ne hij with h | h
      · exact key j hj i h γ h2 h1
      · exact key i hi j h γ h1 h2
    refine ⟨hA, hA', fun i hi α β hα hβ => ?_⟩
    -- (b): linkage
    by_contra hnr
    have hαβ : α ≠ β := fun h => hA i hi α hα (h ▸ hβ)
    have hnr' : ¬ (c.kempeGraph α β).Reachable (y i) x := fun h => hnr h.symm
    have hFi1 := hF.prefix (m := i + 1) (by omega) (by omega)
    have hsw := hFi1.kempeSwap (α := α) (β := β) (by simpa using hnr') (by
      intro q hq _
      simp only [Nat.add_sub_cancel] at hq
      exact ⟨hA q (by omega) α hα, fun hq' => hA' q (by omega) i hi (by omega) β hq' hβ⟩)
    simp only [Nat.add_sub_cancel] at hsw
    have hcm' := kempeSwap_isColMinus (α := α) (β := β) hcm (w := y i) hnr'
    have hx' : (c.kempeSwap α β (y i)).IsFree x α := by
      rw [isFree_kempeSwap_of_not_reachable c α β hnr']
      exact hα
    have hyi' : (c.kempeSwap α β (y i)).IsFree (y i) α := by
      rw [isFree_kempeSwap_of_reachable c α β (Reachable.refl _), Equiv.swap_apply_left]
      exact hβ
    exact hsw.not_common_x hG hcm' (Nat.lt_succ_self i) hx' hyi'

end Overfull
-- ===== source: jt-overfull-critical-graphs/Overfull/VAL.lean =====
/-
-/

/-!
# Vizing's Adjacency Lemma (CCJS Lemma 2.1)

**VAL** (Vizing 1965). Let `G` be of class two and `xy` an edge such that `G − xy` has a
`Δ(G)`-edge-colouring. Then `x` has at least `Δ − d(y) + 1` neighbours of degree `Δ` other
than `y` (`val`).

Proof: take a multifan at `x` of maximal length. By maximality every colour missing at a fan
vertex colours an edge from `x` to another fan vertex, so the colours missing at fan vertices
are at most the number of fan vertices other than `y`; the fan is elementary (the multifan
lemma), `y` misses `Δ − d(y) + 1` colours and every other fan vertex of degree below `Δ` misses
at least one.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The neighbours of `v` joined to `v` by a coloured edge. -/
noncomputable def colNbrs {k : ℕ} (c : PEC G (Fin k)) (v : V) : Finset V :=
  by classical exact (G.neighborFinset v).filter fun u => c.col v u ≠ none

/-- Missing colours plus coloured edges at `v` make up all `k` colours. -/
theorem card_missing_add_colNbrs {k : ℕ} (c : PEC G (Fin k)) (v : V) :
    #(missing c v) + #(colNbrs c v) = k := by
  classical
  have hpres : #(univ.filter fun γ : Fin k => ¬ c.IsFree v γ) = #(colNbrs c v) := by
    symm
    refine card_bij (fun u hu => (c.col v u).get (Option.isSome_iff_ne_none.2
      (by simp only [colNbrs, mem_filter] at hu; exact hu.2))) (fun u hu => ?_) ?_ ?_
    · simp only [mem_filter, mem_univ, true_and, IsFree, not_forall, not_not]
      exact ⟨u, by simp⟩
    · intro u hu u' hu' h
      have h1 := Option.some_get (Option.isSome_iff_ne_none.2
        (by simp only [colNbrs, mem_filter] at hu; exact hu.2))
      have h2 := Option.some_get (Option.isSome_iff_ne_none.2
        (by simp only [colNbrs, mem_filter] at hu'; exact hu'.2))
      rw [h] at h1
      exact c.col_proper h1.symm h2.symm
    · intro γ hγ
      simp only [mem_filter, mem_univ, true_and, IsFree, not_forall, not_not] at hγ
      obtain ⟨u, hu⟩ := hγ
      refine ⟨u, ?_, by simp [hu]⟩
      simp only [colNbrs, mem_filter, mem_neighborFinset]
      exact ⟨c.col_adj hu, by rw [hu]; exact Option.some_ne_none _⟩
  rw [← hpres, missing, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- Coloured edges at a vertex for a colouring of `G − ab`. -/
theorem IsColMinus.card_colNbrs {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (v : V) : #(colNbrs c v) + (if v = a ∨ v = b then 1 else 0) = G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree]
  split_ifs with hv
  · have hother : ∃ w, G.Adj v w ∧ c.col v w = none ∧
        colNbrs c v = (G.neighborFinset v).erase w := by
      rcases hv with rfl | rfl
      · refine ⟨b, hcm.adj, hcm.uncol, ?_⟩
        ext u
        simp only [colNbrs, mem_filter, mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨hu, hcol⟩
          exact ⟨fun h => hcol (h ▸ hcm.uncol), hu⟩
        · rintro ⟨hne, hu⟩
          exact ⟨hu, hcm.total _ _ hu (fun h => hne (by
            rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h1, -⟩
            · exact h
            · exact absurd h1 hcm.adj.ne))⟩
      · refine ⟨a, hcm.adj.symm, by rw [c.col_symm]; exact hcm.uncol, ?_⟩
        ext u
        simp only [colNbrs, mem_filter, mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨hu, hcol⟩
          exact ⟨fun h => hcol (by rw [h, c.col_symm]; exact hcm.uncol), hu⟩
        · rintro ⟨hne, hu⟩
          exact ⟨hu, hcm.total _ _ hu (fun h => hne (by
            rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h⟩
            · exact absurd h1.symm hcm.adj.ne
            · exact h))⟩
    obtain ⟨w, hw, -, heq⟩ := hother
    rw [heq, card_erase_of_mem ((mem_neighborFinset _ _ _).2 hw)]
    have : 0 < #(G.neighborFinset v) := card_pos.2 ⟨w, (mem_neighborFinset _ _ _).2 hw⟩
    omega
  · push Not at hv
    rw [add_zero]
    congr 1
    ext u
    simp only [colNbrs, mem_filter, mem_neighborFinset, and_iff_left_iff_imp]
    intro hu
    refine hcm.total _ _ hu fun h => ?_
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hv.1 h1
    · exact hv.2 h1

/-! ### Maximal multifans -/

theorem IsMultifan.length_le {k : ℕ} {c : PEC G (Fin k)} {x : V} {L : ℕ} {y : ℕ → V}
    (hF : IsMultifan c x L y) : L ≤ Fintype.card V := by
  have := card_le_card_of_injOn (s := range L) (t := (univ : Finset V)) y
    (fun i _ => mem_univ _) (fun i hi j hj h => hF.inj i (by simpa using hi) j (by simpa using hj) h)
  simpa using this

/-- A multifan at `x` starting with `y₀` that cannot be extended: every neighbour of `x` outside
the fan has an edge colour missing at no fan vertex. -/
theorem exists_maximal_multifan {k : ℕ} (c : PEC G (Fin k)) {x y₀ : V} (hadj : G.Adj x y₀)
    (huncol : c.col x y₀ = none) :
    ∃ L y, IsMultifan c x L y ∧ y 0 = y₀ ∧
      ∀ z, G.Adj x z → (∀ i < L, y i ≠ z) → ∀ γ, c.col x z = some γ → ∀ j < L,
        ¬ c.IsFree (y j) γ := by
  classical
  let P : ℕ → Prop := fun L => ∃ y : ℕ → V, IsMultifan c x L y ∧ y 0 = y₀
  have hP1 : P 1 := ⟨fun _ => y₀, ⟨Nat.one_pos, huncol, fun i _ => hadj,
    fun i hi j hj _ => by omega, fun i hi hi' => by omega⟩, rfl⟩
  set N := Fintype.card V
  have hN : 1 ≤ N := Fintype.card_pos_iff.2 ⟨x⟩
  have hspec : P (Nat.findGreatest P N) := Nat.findGreatest_spec hN hP1
  obtain ⟨y, hF, hy0⟩ := hspec
  refine ⟨_, y, hF, hy0, fun z hz hzF γ hγ j hj hfree => ?_⟩
  set L := Nat.findGreatest P N
  -- extend the fan by `z`
  let y' : ℕ → V := fun i => if i = L then z else y i
  have hF' : IsMultifan c x (L + 1) y' := by
    refine ⟨Nat.succ_pos L, ?_, fun i hi => ?_, fun i hi i' hi' h => ?_, fun i hi0 hi => ?_⟩
    · simp only [y', show (0 : ℕ) ≠ L by have := hF.pos; omega, if_false]
      exact hF.uncol
    · by_cases h : i = L
      · simp only [y', h, ite_true]; exact hz
      · simp only [y', h, if_false]; exact hF.adj i (by omega)
    · by_cases h1 : i = L <;> by_cases h2 : i' = L <;> simp only [y', h1, h2, ite_true,
        if_false] at h
      · omega
      · exact absurd h.symm (hzF i' (by omega))
      · exact absurd h (hzF i (by omega))
      · exact hF.inj i (by omega) i' (by omega) h
    · by_cases h : i = L
      · refine ⟨j, by omega, γ, by simp only [y', h, ite_true]; exact hγ, ?_⟩
        simp only [y', show j ≠ L by omega, if_false]
        exact hfree
      · obtain ⟨j', hj', δ, hδ, hδf⟩ := hF.step i hi0 (by omega)
        refine ⟨j', hj', δ, by simp only [y', h, if_false]; exact hδ, ?_⟩
        simp only [y', show j' ≠ L by omega, if_false]
        exact hδf
  have hle : L + 1 ≤ N := hF'.length_le
  have := Nat.findGreatest_is_greatest (Nat.lt_succ_self L) hle
  exact this ⟨y', hF', by simp [y', show (0 : ℕ) ≠ L by have := hF.pos; omega, hy0]⟩

/-- **Vizing's Adjacency Lemma** (CCJS Lemma 2.1). If `G` is of class two and `G − xy` has a
`Δ(G)`-edge-colouring, then `x` has at least `Δ − d(y) + 1` neighbours of degree `Δ` other than
`y`. -/
theorem val (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {x y₀ : V}
    (hcm : IsColMinus c x y₀) :
    G.maxDegree + 1 ≤ G.degree y₀ +
      #((G.neighborFinset x).filter fun z => z ≠ y₀ ∧ G.degree z = G.maxDegree) := by
  classical
  obtain ⟨L, y, hF, hy0, hmax⟩ := exists_maximal_multifan c hcm.adj hcm.uncol
  subst hy0
  obtain ⟨hA, hA', -⟩ := multifan_elementary hG L c x y hcm hF
  -- each colour missing at a fan vertex colours an edge from `x` to a later fan vertex
  have hidx : ∀ p ∈ (range L).sigma fun j => missing c (y j),
      ∃ i ∈ (range L).erase 0, c.col x (y i) = some p.2 := by
    rintro ⟨j, γ⟩ hp
    simp only [mem_sigma, mem_range, mem_missing] at hp
    have hpres : ¬ c.IsFree x γ := fun h => hA j hp.1 γ h hp.2
    simp only [IsFree, not_forall, not_not] at hpres
    obtain ⟨z, hz⟩ := hpres
    by_cases hzF : ∀ i < L, y i ≠ z
    · exact absurd hp.2 (hmax z (c.col_adj hz) hzF γ hz j hp.1)
    · push Not at hzF
      obtain ⟨i, hi, rfl⟩ := hzF
      refine ⟨i, mem_erase.2 ⟨fun h0 => ?_, mem_range.2 hi⟩, hz⟩
      subst h0
      rw [hF.uncol] at hz
      simp at hz
  choose! idx hidxmem hidxcol using hidx
  have hinj : Set.InjOn idx ((range L).sigma fun j => missing c (y j) : Set _) := by
    rintro ⟨j, γ⟩ hp ⟨j', γ'⟩ hp' h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_missing] at hp hp'
    have hc1 := hidxcol ⟨j, γ⟩ (mem_sigma.2 ⟨mem_range.2 hp.1, mem_missing.2 hp.2⟩)
    have hc2 := hidxcol ⟨j', γ'⟩ (mem_sigma.2 ⟨mem_range.2 hp'.1, mem_missing.2 hp'.2⟩)
    simp only at h hc1 hc2
    rw [h, hc2] at hc1
    have hγ : γ' = γ := Option.some_injective _ hc1
    subst hγ
    by_cases hjj : j = j'
    · subst hjj; rfl
    · exact absurd hp'.2 (hA' j hp.1 j' hp'.1 hjj γ' hp.2)
  have hsum := card_le_card_of_injOn idx (fun p hp => hidxmem p hp) hinj
  rw [card_sigma, card_erase_of_mem (mem_range.2 hF.pos), card_range] at hsum
  -- missing colours at the fan vertices
  have hmiss : ∀ j < L, #(missing c (y j)) + G.degree (y j) =
      G.maxDegree + (if j = 0 then 1 else 0) := by
    intro j hj
    have h1 := card_missing_add_colNbrs c (y j)
    have h2 := hcm.card_colNbrs (y j)
    have hx : y j ≠ x := (hF.adj j hj).ne.symm
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true, or_true] at h2 ⊢
      omega
    · have hy : y j ≠ y 0 := fun h => hj0 (hF.inj j hj 0 hF.pos h)
      simp only [hj0, hx, hy, if_false, or_self] at h2 ⊢
      omega
  have hdeg : ∀ j, G.degree (y j) ≤ G.maxDegree := fun j => G.degree_le_maxDegree _
  -- the fan vertices of degree `Δ` other than `y₀`
  set E := (range L).erase 0
  set D := E.filter fun j => G.degree (y j) = G.maxDegree
  have hlow : #E - #D ≤ ∑ j ∈ E, #(missing c (y j)) := by
    have hge : ∀ j ∈ E, (if G.degree (y j) ≠ G.maxDegree then 1 else 0) ≤
        #(missing c (y j)) := by
      intro j hj
      simp only [E, mem_erase, mem_range] at hj
      have := hmiss j hj.2
      simp only [hj.1, if_false, add_zero] at this
      have := hdeg j
      split_ifs <;> omega
    have hs := sum_le_sum hge
    rw [sum_boole] at hs
    simp only [ne_eq] at hs
    have := card_filter_add_card_filter_not (s := E) (fun j => G.degree (y j) = G.maxDegree)
    simp only [D] at this ⊢
    push_cast at hs
    omega
  have hsplit : ∑ j ∈ range L, #(missing c (y j)) =
      #(missing c (y 0)) + ∑ j ∈ E, #(missing c (y j)) :=
    (add_sum_erase _ _ (mem_range.2 hF.pos)).symm
  have h0 := hmiss 0 hF.pos
  simp only [ite_true] at h0
  have hD : #D ≤ #((G.neighborFinset x).filter fun z => z ≠ y 0 ∧ G.degree z = G.maxDegree) := by
    refine card_le_card_of_injOn y (fun j hj => ?_) (fun i hi j hj h => ?_)
    · simp only [D, E, mem_filter, mem_erase, mem_range, coe_filter, Set.mem_ofPred_eq] at hj
      simp only [mem_filter, mem_neighborFinset, coe_filter, Set.mem_ofPred_eq]
      exact ⟨hF.adj j hj.1.2, fun h => hj.1.1 (hF.inj j hj.1.2 0 hF.pos h), hj.2⟩
    · simp only [D, E, coe_filter, mem_erase, mem_range, Set.mem_ofPred_eq] at hi hj
      exact hF.inj i hi.1.2 j hj.1.2 h
  have hEcard : #E = L - 1 := by
    rw [card_erase_of_mem (mem_range.2 hF.pos), card_range]
  have hDE : #D ≤ #E := card_filter_le _ _
  omega

end Overfull
-- ===== source: jt-overfull-critical-graphs/Overfull/Linkage.lean =====
/-
-/

/-!
# Restricting multifans, Kempe swaps, linkage (CCJS Lemma 2.3), Parity Lemma

* `kempeSwap_col_of_ne`, `kempeSwap_isFree_of_ne`: an `(α, β)`-swap changes neither edges nor
  missing colours outside `{α, β}`.
* `IsMultifan.restrict`: the fan vertices indexed by a set `T ∋ 0` in which every index has an
  earlier `parent` form a multifan (possibly for another colouring).
* `multifan_linked_of_lt` (CCJS Lemma 2.3 (b), in the form used): for `i < j`, `δ` missing at
  `yᵢ`, `λ` missing at `yⱼ`, if `yᵢ, yⱼ` are `(δ, λ)`-unlinked then `x` lies on the
  `(δ, λ)`-chain of `yⱼ`.
* `multifan_linked_of_closed` (CCJS Lemma 2.3 (a)): if `i, j` lie in a parent-closed index set
  none of whose fan edges is coloured `δ` or `λ`, then `yᵢ, yⱼ` are `(δ, λ)`-linked.
* `parity` (CCJS Lemma 3.1): the number of vertices missing a colour has the parity of `n`.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Kempe swaps outside the two colours -/

theorem kempeSwap_col_of_ne {k : ℕ} (c : PEC G (Fin k)) (α β : Fin k) (w u v : V)
    {γ : Fin k} (hγ : c.col u v = some γ) (hα : γ ≠ α) (hβ : γ ≠ β) :
    (c.kempeSwap α β w).col u v = some γ := by
  rw [kempeSwap_col]
  by_cases hu : (c.kempeGraph α β).Reachable w u
  · rw [kempeSwapFun_of_reachable c α β hu v, hγ]
    simp [Equiv.swap_apply_of_ne_of_ne hα hβ]
  · rw [kempeSwapFun_of_not_reachable c α β hu v, hγ]

theorem kempeSwap_isFree_of_ne {k : ℕ} (c : PEC G (Fin k)) (α β : Fin k) (w v : V)
    {γ : Fin k} (hα : γ ≠ α) (hβ : γ ≠ β) :
    (c.kempeSwap α β w).IsFree v γ ↔ c.IsFree v γ := by
  by_cases hv : (c.kempeGraph α β).Reachable w v
  · rw [isFree_kempeSwap_of_reachable c α β hv, Equiv.swap_apply_of_ne_of_ne hα hβ]
  · exact isFree_kempeSwap_of_not_reachable c α β hv γ

/-! ### Restriction -/

/-! ### Linkage -/

/-! ### Parity Lemma -/

end Overfull
-- ===== source: jt-overfull-critical-graphs/Overfull/Kierstead.lean =====
/-
-/

/-!
# Kierstead paths (Kierstead 1984, Lemma 2; Zhang 2000)

A *Kierstead path* `y₀ y₁ … y_{L−1}` for a colouring `c` of `G − y₀y₁` is a path of distinct
vertices in which the colour of every edge `yᵢ yᵢ₊₁`, `i ≥ 1`, is missing at some earlier
`yⱼ`, `j < i` (`IsKierstead`).

`kierstead_elementary` (H. A. Kierstead, *On the chromatic index of multigraphs without large
triangles*, JCTB 36 (1984), Lemma 2, adapted to `Δ` colours as observed by L. Zhang, Graphs
Combin. 16 (2000)): in a class-two graph, if every interior vertex `yₘ`, `2 ≤ m ≤ L − 2`, has
degree less than `Δ`, the vertex set of a Kierstead path is elementary. The proof is Kierstead's
double induction (on the length, then on the distance between two vertices sharing a missing
colour), with `(θ, δ)`-Kempe swaps.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A Kierstead path of length `L` (vertices `y 0, …, y (L − 1)`) for the uncoloured edge
`y₀ y₁`. -/
structure IsKierstead {k : ℕ} (c : PEC G (Fin k)) (L : ℕ) (y : ℕ → V) : Prop where
  two : 2 ≤ L
  uncol : c.col (y 0) (y 1) = none
  adj : ∀ i, i + 1 < L → G.Adj (y i) (y (i + 1))
  inj : ∀ i < L, ∀ j < L, y i = y j → i = j
  step : ∀ i, 1 ≤ i → i + 1 < L →
    ∃ j < i, ∃ γ, c.col (y i) (y (i + 1)) = some γ ∧ c.IsFree (y j) γ

theorem IsKierstead.prefix {k : ℕ} {c : PEC G (Fin k)} {L m : ℕ} {y : ℕ → V}
    (hK : IsKierstead c L y) (hm : m ≤ L) (h2 : 2 ≤ m) : IsKierstead c m y :=
  ⟨h2, hK.uncol, fun i hi => hK.adj i (by omega),
    fun i hi j hj h => hK.inj i (by omega) j (by omega) h,
    fun i h1 hi => hK.step i h1 (by omega)⟩

theorem IsColMinus.symm {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b) :
    IsColMinus c b a :=
  ⟨hcm.adj.symm, by rw [c.col_symm]; exact hcm.uncol,
    fun u v huv hne => hcm.total u v huv (fun h => hne (h.trans Sym2.eq_swap))⟩

theorem IsColMinus.exists_free_right {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) : ∃ γ, c.IsFree b γ :=
  hcm.symm.exists_free_left

/-- A vertex of degree below `Δ` misses some colour. -/
theorem exists_free_of_degree_lt (c : PEC G (Fin G.maxDegree)) {v : V}
    (h : G.degree v < G.maxDegree) : ∃ γ, c.IsFree v γ := by
  have h1 := card_missing_add_colNbrs c v
  have h2 : #(colNbrs c v) ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    classical
    exact card_le_card (filter_subset _ _)
  obtain ⟨γ, hγ⟩ : (missing c v).Nonempty := by
    rw [← card_pos]
    omega
  exact ⟨γ, mem_missing.1 hγ⟩

/-- After recolouring the edge `u v` with a colour free at both ends, its old colour is free at
`u`. -/
theorem isFree_setEdge_old {k : ℕ} (c : PEC G (Fin k)) {u v : V} (θ : Fin k) (hadj : G.Adj u v)
    (hu : c.IsFree u θ) (hv : c.IsFree v θ) {γ : Fin k} (hγ : c.col u v = some γ) :
    (c.setEdge θ hadj hu hv).IsFree u γ := by
  intro w hw
  by_cases hwv : w = v
  · subst hwv
    rw [setEdge_col, updFun_left] at hw
    have : θ = γ := Option.some_injective _ hw
    subst this
    exact hu w hγ
  · rw [setEdge_col, updFun_of_ne] at hw
    · exact hwv (c.col_proper hw hγ)
    · rintro (⟨-, h⟩ | ⟨rfl, rfl⟩)
      · exact hwv h
      · exact hadj.ne rfl

/-- The `(θ, δ)`-swap at `w` does not touch the uncoloured edge. -/
theorem kempeSwap_col_none {k : ℕ} (c : PEC G (Fin k)) (θ δ : Fin k) (w : V) {u v : V}
    (h : c.col u v = none) : (c.kempeSwap θ δ w).col u v = none := by
  simp only [kempeSwap_col, kempeSwapFun]
  split_ifs <;> simp [h]

/-- **Kierstead's lemma** (Kierstead 1984, Lemma 2; Zhang 2000). In a class-two graph, the vertex
set of a Kierstead path whose interior vertices `y₂, …, y_{L−2}` have degree less than `Δ` is
elementary. -/
theorem kierstead_elementary (hG : IsClassTwo G) :
    ∀ (L : ℕ) (c : PEC G (Fin G.maxDegree)) (y : ℕ → V), IsColMinus c (y 0) (y 1) →
      IsKierstead c L y → (∀ m, 2 ≤ m → m + 1 < L → G.degree (y m) < G.maxDegree) →
      ∀ i j, i < j → j < L → ∀ θ, c.IsFree (y i) θ → ¬ c.IsFree (y j) θ := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro c y hcm hK hdeg i j hij hj θ hθi hθj
    by_cases hjL : j + 1 < L
    · exact ih (j + 1) (by omega) c y hcm (hK.prefix (by omega) (by omega))
        (fun m h2 hm => hdeg m h2 (by omega)) i j hij (by omega) θ hθi hθj
    have hjeq : j = L - 1 := by omega
    subst hjeq
    -- secondary induction on the distance `L − 1 − i`, over all colourings
    suffices H : ∀ d (c : PEC G (Fin G.maxDegree)) i, IsColMinus c (y 0) (y 1) →
        IsKierstead c L y → L - 1 - i = d → i < L - 1 → ∀ θ, c.IsFree (y i) θ →
        c.IsFree (y (L - 1)) θ → False from H _ c i hcm hK rfl hij θ hθi hθj
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro c i hcm hK hd hi θ hθi hθj
      -- the prefix `y₀ … y_{L−2}` is elementary (primary induction)
      have hpre : ∀ a b, a < b → b < L - 1 → ∀ γ, c.IsFree (y a) γ → ¬ c.IsFree (y b) γ := by
        intro a b hab hb γ
        exact ih (L - 1) (by omega) c y hcm (hK.prefix (by omega) (by omega))
          (fun m h2 hm => hdeg m h2 (by omega)) a b hab hb γ
      have huniq : ∀ a b, a < L - 1 → b < L - 1 → ∀ γ, c.IsFree (y a) γ → c.IsFree (y b) γ →
          a = b := by
        intro a b ha hb γ h1 h2
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hpre a b h hb γ h1 h2
        · exact hpre b a h ha γ h2 h1
      by_cases hadjc : i + 2 = L
      · -- adjacent vertices `y_{L−2}, y_{L−1}`
        have hiL : i + 1 = L - 1 := by omega
        rw [← hiL] at hθj
        by_cases hi0 : i = 0
        · subst hi0
          refine not_total_of_classTwo hG (c.setEdge θ hcm.adj hθi hθj) fun u v huv => ?_
          by_cases h : s(u, v) = s(y 0, y 1)
          · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp
            · rw [PEC.col_symm]; simp
          · exact extends_setEdge c θ hcm.adj hθi hθj u v (hcm.total u v huv h)
        · obtain ⟨m, hmi, γ, hγ, hγm⟩ := hK.step i (by omega) (by omega)
          have hadj := hK.adj i (by omega)
          set c' := c.setEdge θ hadj hθi hθj
          have hne0 : ∀ a b, a + 1 ≤ i → ¬ ((y a = y i ∧ y b = y (i + 1)) ∨
              (y a = y (i + 1) ∧ y b = y i)) := by
            intro a b ha h
            rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
            · have := hK.inj a (by omega) i (by omega) h1; omega
            · have := hK.inj a (by omega) (i + 1) (by omega) h1; omega
          have hcm' : IsColMinus c' (y 0) (y 1) := by
            refine ⟨hcm.adj, ?_, fun u v huv hne => extends_setEdge c θ hadj hθi hθj u v
              (hcm.total u v huv hne)⟩
            show updFun c.col (y i) (y (i + 1)) (some θ) (y 0) (y 1) = none
            rw [updFun_of_ne _ (hne0 0 1 (by omega)), hcm.uncol]
          have hK' : IsKierstead c' (i + 1) y := by
            refine ⟨by omega, hcm'.uncol, fun a ha => hK.adj a (by omega),
              fun a ha b hb h => hK.inj a (by omega) b (by omega) h, fun a h1 ha => ?_⟩
            obtain ⟨b, hb, δ, hδ, hδf⟩ := hK.step a h1 (by omega)
            refine ⟨b, hb, δ, ?_, ?_⟩
            · show updFun c.col (y i) (y (i + 1)) (some θ) (y a) (y (a + 1)) = some δ
              rw [updFun_of_ne _ (hne0 a (a + 1) (by omega)), hδ]
            · rw [isFree_setEdge_of_ne c θ hadj hθi hθj
                (fun h => by have := hK.inj b (by omega) i (by omega) h; omega)
                (fun h => by have := hK.inj b (by omega) (i + 1) (by omega) h; omega)]
              exact hδf
          refine ih (i + 1) (by omega) c' y hcm' hK' (fun m h2 hm => hdeg m h2 (by omega))
            m i hmi (by omega) γ ?_ (isFree_setEdge_old c θ hadj hθi hθj hγ)
          rw [isFree_setEdge_of_ne c θ hadj hθi hθj
            (fun h => by have := hK.inj m (by omega) i (by omega) h; omega)
            (fun h => by have := hK.inj m (by omega) (i + 1) (by omega) h; omega)]
          exact hγm
      · -- `i + 2 < L`: a colour `δ` missing at `y_{i+1}`
        have hδex : ∃ δ, c.IsFree (y (i + 1)) δ := by
          by_cases h1 : i + 1 = 1
          · rw [h1]; exact hcm.exists_free_right
          · exact exists_free_of_degree_lt c (hdeg (i + 1) (by omega) (by omega))
        obtain ⟨δ, hδ⟩ := hδex
        have hδθ : δ ≠ θ := fun h => hpre i (i + 1) (by omega) (by omega) θ hθi (h ▸ hδ)
        set K := c.kempeGraph θ δ
        set w := y (i + 1)
        set c' := c.kempeSwap θ δ w
        have hcm' : IsColMinus c' (y 0) (y 1) :=
          ⟨hcm.adj, kempeSwap_col_none c θ δ w hcm.uncol,
            fun u v huv hne => extends_kempeSwap c θ δ w u v (hcm.total u v huv hne)⟩
        have hθw : c'.IsFree w θ := by
          rw [isFree_kempeSwap_of_reachable c θ δ (Reachable.refl _), Equiv.swap_apply_left]
          exact hδ
        by_cases hr : K.Reachable w (y i)
        · -- the chain ends at `y_i`: the whole path stays a Kierstead path
          have hθi' : c'.IsFree (y i) δ := by
            rw [isFree_kempeSwap_of_reachable c θ δ hr, Equiv.swap_apply_right]
            exact hθi
          have hlast : ¬ K.Reachable w (y (L - 1)) := by
            intro h
            exact not_three_linked c (u := w) (v := y i) (w := y (L - 1))
              (fun h' => by have := hK.inj (i + 1) (by omega) i (by omega) h'; omega)
              (fun h' => by have := hK.inj (i + 1) (by omega) (L - 1) (by omega) h'; omega)
              (fun h' => by have := hK.inj i (by omega) (L - 1) (by omega) h'; omega)
              (Or.inr hδ) (Or.inl hθi) (Or.inl hθj) hr h
          have hK' : IsKierstead c' L y := by
            refine ⟨hK.two, hcm'.uncol, hK.adj, hK.inj, fun m h1 hm => ?_⟩
            obtain ⟨l, hl, γ, hγ, hγf⟩ := hK.step m h1 hm
            by_cases hγθ : γ = θ
            · subst hγθ
              have hli : l = i := huniq l i (by omega) (by omega) _ hγf hθi
              subst hli
              by_cases hym : K.Reachable w (y m)
              · refine ⟨l, hl, δ, ?_, hθi'⟩
                rw [kempeSwap_col, kempeSwapFun_of_reachable c _ δ hym, hγ]
                simp
              · have hm1 : l + 1 < m := by
                  rcases Nat.lt_or_ge (l + 1) m with h | h
                  · exact h
                  · exact absurd (by have : m = l + 1 := by omega
                                     rw [this]) hym
                refine ⟨l + 1, hm1, γ, ?_, hθw⟩
                rw [kempeSwap_col, kempeSwapFun_of_not_reachable c γ δ hym, hγ]
            · by_cases hγδ : γ = δ
              · subst hγδ
                have hli : l = i + 1 := huniq l (i + 1) (by omega) (by omega) _ hγf hδ
                subst hli
                by_cases hym : K.Reachable w (y m)
                · refine ⟨i + 1, hl, θ, ?_, hθw⟩
                  rw [kempeSwap_col, kempeSwapFun_of_reachable c θ γ hym, hγ]
                  simp
                · refine ⟨i, by omega, γ, ?_, hθi'⟩
                  rw [kempeSwap_col, kempeSwapFun_of_not_reachable c θ γ hym, hγ]
              · exact ⟨l, hl, γ, kempeSwap_col_of_ne c θ δ w _ _ hγ hγθ hγδ,
                  (kempeSwap_isFree_of_ne c θ δ w _ hγθ hγδ).2 hγf⟩
          refine ihd (L - 1 - (i + 1)) (by omega) c' (i + 1) hcm' hK' rfl (by omega) θ hθw ?_
          rw [isFree_kempeSwap_of_not_reachable c θ δ hlast]
          exact hθj
        · -- the chain avoids `y_i`: the prefix up to `y_{i+1}` stays a Kierstead path
          have hK' : IsKierstead c' (i + 2) y := by
            refine ⟨by omega, hcm'.uncol, fun a ha => hK.adj a (by omega),
              fun a ha b hb h => hK.inj a (by omega) b (by omega) h, fun m h1 hm => ?_⟩
            obtain ⟨l, hl, γ, hγ, hγf⟩ := hK.step m h1 (by omega)
            have hγθ : γ ≠ θ := fun h => by
              have := huniq l i (by omega) (by omega) γ hγf (h ▸ hθi); omega
            have hγδ : γ ≠ δ := fun h => by
              have := huniq l (i + 1) (by omega) (by omega) γ hγf (h ▸ hδ); omega
            exact ⟨l, hl, γ, kempeSwap_col_of_ne c θ δ w _ _ hγ hγθ hγδ,
              (kempeSwap_isFree_of_ne c θ δ w _ hγθ hγδ).2 hγf⟩
          refine ih (i + 2) (by omega) c' y hcm' hK' (fun m h2 hm => hdeg m h2 (by omega))
            i (i + 1) (by omega) (by omega) θ ?_ hθw
          rw [isFree_kempeSwap_of_not_reachable c θ δ hr]
          exact hθi

end Overfull
-- ===== source: jt-overfull-critical-graphs/Overfull/Shift.lean =====
/-
-/

/-!
# Moving the uncoloured edge

`unsetEdge c x y` uncolours the edge `x y`. Together with `setEdge` of the Vizing entry this moves
the uncoloured edge: from a colouring of `G − y₀y₁` in which `y₁y₂` has a colour `δ` missing at
`y₀`, uncolouring `y₁y₂` and colouring `y₀y₁` with `δ` gives a colouring of `G − y₁y₂`
(`shift`). The missing colours change only at the three vertices involved.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Uncolour the edge `x y`. -/
def unsetEdge {k : ℕ} (c : PEC G (Fin k)) (x y : V) : PEC G (Fin k) where
  col := updFun c.col x y none
  col_symm u v := by
    unfold updFun
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rw [if_pos h, if_pos (by tauto)]
    · rw [if_neg h, if_neg (by tauto), c.col_symm]
  col_adj := fun {u v γ} h => by
    unfold updFun at h
    split_ifs at h
    exact c.col_adj h
  col_proper := fun {u v w γ} h1 h2 => by
    unfold updFun at h1 h2
    split_ifs at h1 h2
    exact c.col_proper h1 h2

theorem unsetEdge_col_of_ne {k : ℕ} (c : PEC G (Fin k)) {x y u v : V}
    (h : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) : (unsetEdge c x y).col u v = c.col u v :=
  updFun_of_ne _ h

theorem unsetEdge_col_self {k : ℕ} (c : PEC G (Fin k)) (x y : V) :
    (unsetEdge c x y).col x y = none :=
  updFun_left _

/-- Vertices other than `x, y` keep their missing colours. -/
theorem isFree_unsetEdge_of_ne {k : ℕ} (c : PEC G (Fin k)) {x y w : V} (hwx : w ≠ x)
    (hwy : w ≠ y) (γ : Fin k) : (unsetEdge c x y).IsFree w γ ↔ c.IsFree w γ := by
  constructor <;> intro h u hu
  · exact h u (by rw [unsetEdge_col_of_ne c (by tauto)]; exact hu)
  · exact h u (by rw [unsetEdge_col_of_ne c (by tauto)] at hu; exact hu)

/-- At `x`, the old colour of `x y` becomes missing, the other missing colours are kept. -/
theorem isFree_unsetEdge_left {k : ℕ} (c : PEC G (Fin k)) {x y : V} (hxy : x ≠ y) {δ : Fin k}
    (hδ : c.col x y = some δ) (γ : Fin k) :
    (unsetEdge c x y).IsFree x γ ↔ γ = δ ∨ c.IsFree x γ := by
  constructor
  · intro h
    by_cases hγ : γ = δ
    · exact Or.inl hγ
    · refine Or.inr fun u hu => ?_
      by_cases huy : u = y
      · subst huy
        exact hγ (Option.some_injective _ (hu.symm.trans hδ))
      · exact h u (by rw [unsetEdge_col_of_ne c (by tauto)]; exact hu)
  · rintro (rfl | h) u hu
    · by_cases huy : u = y
      · subst huy
        rw [unsetEdge_col_self] at hu
        cases hu
      · rw [unsetEdge_col_of_ne c (by tauto)] at hu
        exact huy (c.col_proper hu hδ)
    · by_cases huy : u = y
      · subst huy
        rw [unsetEdge_col_self] at hu
        cases hu
      · rw [unsetEdge_col_of_ne c (by tauto)] at hu
        exact h u hu

theorem isFree_unsetEdge_right {k : ℕ} (c : PEC G (Fin k)) {x y : V} (hxy : x ≠ y) {δ : Fin k}
    (hδ : c.col x y = some δ) (γ : Fin k) :
    (unsetEdge c x y).IsFree y γ ↔ γ = δ ∨ c.IsFree y γ := by
  have h' : (unsetEdge c x y) = (unsetEdge c y x) := by
    cases c
    simp only [unsetEdge, PEC.mk.injEq]
    funext u v
    unfold updFun
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rw [if_pos h, if_pos (by tauto)]
    · rw [if_neg h, if_neg (by tauto)]
  rw [h']
  exact isFree_unsetEdge_left c hxy.symm (by rw [c.col_symm]; exact hδ) γ

end Overfull
-- ===== source: jt-overfull-critical-graphs/Overfull/Kierstead4.lean =====
/-
-/

/-!
# Kierstead paths with four vertices

CCJS Lemma 2.4 (Kostochka–Stiebitz; Stiebitz–Scheide–Toft–Favrholdt, Theorem 3.3). For a
Kierstead path `a b u v` with respect to the uncoloured edge `ab`:

* (a) if `d(b) < Δ` or `d(u) < Δ`, then `{a, b, u, v}` is elementary;
* (b) at most one colour missing at `a` or `b` is missing at `v`.

The proof here does not follow the book. Its tools are the multifan lemma, Kempe swaps of the
`a`–`b` chain (which keep `φ̄(a) ∪ φ̄(b)` and `φ̄(v)`), and moving the uncoloured edge to `bu`.
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A Kierstead path `a b u v` for the uncoloured edge `ab`, with `δ = φ(bu)` and `γ = φ(uv)`. -/
structure IsK4 {k : ℕ} (c : PEC G (Fin k)) (a b u v : V) (δ γ : Fin k) : Prop where
  cm : IsColMinus c a b
  bu : c.col b u = some δ
  uv : c.col u v = some γ
  freeδ : c.IsFree a δ
  freeγ : c.IsFree a γ ∨ c.IsFree b γ
  au : a ≠ u
  av : a ≠ v
  bv : b ≠ v

namespace IsK4

variable {k : ℕ} {c : PEC G (Fin k)} {a b u v : V} {δ γ : Fin k}

theorem adj_bu (h : IsK4 c a b u v δ γ) : G.Adj b u := c.col_adj h.bu

theorem adj_uv (h : IsK4 c a b u v δ γ) : G.Adj u v := c.col_adj h.uv

theorem ab (h : IsK4 c a b u v δ γ) : a ≠ b := h.cm.adj.ne

theorem bu_ne (h : IsK4 c a b u v δ γ) : b ≠ u := h.adj_bu.ne

theorem uv_ne (h : IsK4 c a b u v δ γ) : u ≠ v := h.adj_uv.ne

theorem δ_ne_γ (h : IsK4 c a b u v δ γ) : δ ≠ γ := by
  rintro rfl
  have h1 : c.col u b = some δ := by rw [c.col_symm]; exact h.bu
  exact h.bv (c.col_proper h1 h.uv)

theorem not_free_v_γ (h : IsK4 c a b u v δ γ) : ¬ c.IsFree v γ := fun hv =>
  hv u (by rw [c.col_symm]; exact h.uv)

end IsK4

/-! ### Colourings of `G − ab` -/

/-- Kempe swaps keep a colouring of `G − ab`. -/
theorem IsColMinus.kempeSwap {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (α β : Fin k) (w : V) : IsColMinus (c.kempeSwap α β w) a b :=
  ⟨hcm.adj, kempeSwap_col_none c α β w hcm.uncol,
    fun x y hxy hne => extends_kempeSwap c α β w x y (hcm.total x y hxy hne)⟩

theorem kempeGraph_comm {k : ℕ} (c : PEC G (Fin k)) (α β : Fin k) :
    c.kempeGraph α β = c.kempeGraph β α := by
  ext x y
  simp only [kempeGraph_adj]
  tauto

/-- The ends of the uncoloured edge: no common missing colour, and linked by every pair. -/
theorem IsColMinus.ab_facts (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) :
    (∀ θ, c.IsFree a θ → ¬ c.IsFree b θ) ∧
    (∀ θ μ, c.IsFree a θ → c.IsFree b μ → (c.kempeGraph θ μ).Reachable a b) := by
  have hF : IsMultifan c b 1 (fun _ => a) :=
    ⟨Nat.one_pos, by rw [c.col_symm]; exact hcm.uncol, fun _ _ => hcm.adj.symm,
      fun i hi j hj _ => by omega, fun i hi hi' => by omega⟩
  obtain ⟨hA, -, hB⟩ := multifan_elementary hG 1 c b (fun _ => a) hcm.symm hF
  refine ⟨fun θ ha hb => hA 0 Nat.one_pos θ hb ha, fun θ μ ha hb => ?_⟩
  have := hB 0 Nat.one_pos μ θ hb ha
  rw [kempeGraph_comm]
  exact this.symm

/-- Swapping a Kempe chain through both ends `a, b` keeps the missing colours of every other
vertex. -/
theorem isFree_kempeSwap_of_linked {k : ℕ} (c : PEC G (Fin k)) {θ μ : Fin k} {a b w : V}
    (hab : (c.kempeGraph θ μ).Reachable a b) (ha : c.IsFree a θ ∨ c.IsFree a μ)
    (hb : c.IsFree b θ ∨ c.IsFree b μ) (hwa : w ≠ a) (hwb : w ≠ b) (hne : a ≠ b) (ε : Fin k) :
    (c.kempeSwap θ μ a).IsFree w ε ↔ c.IsFree w ε := by
  by_cases hr : (c.kempeGraph θ μ).Reachable a w
  · have hw : ¬ c.IsFree w θ ∧ ¬ c.IsFree w μ := by
      constructor <;> intro hw
      · exact not_three_linked c hne hwa.symm hwb.symm ha hb (Or.inl hw) hab hr
      · exact not_three_linked c hne hwa.symm hwb.symm ha hb (Or.inr hw) hab hr
    rw [isFree_kempeSwap_of_reachable c θ μ hr]
    by_cases h1 : ε = θ
    · subst h1
      rw [Equiv.swap_apply_left]
      exact ⟨fun h => absurd h hw.2, fun h => absurd h hw.1⟩
    by_cases h2 : ε = μ
    · subst h2
      rw [Equiv.swap_apply_right]
      exact ⟨fun h => absurd h hw.1, fun h => absurd h hw.2⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · exact isFree_kempeSwap_of_not_reachable c θ μ hr ε

/-! ### The multifan `(b; a, u)` -/

theorem fan_bau (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u : V} {δ : Fin G.maxDegree}
    (hcm : IsColMinus c a b) (hbu : c.col b u = some δ) (hδ : c.IsFree a δ) (hau : a ≠ u) :
    (∀ θ, c.IsFree a θ → ¬ c.IsFree u θ) ∧ (∀ θ, c.IsFree b θ → ¬ c.IsFree u θ) := by
  have hF : IsMultifan c b 2 (fun i => if i = 0 then a else u) := by
    refine ⟨by omega, by simp only [if_true]; rw [c.col_symm]; exact hcm.uncol,
      fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi0 hi => ?_⟩
    · split_ifs
      · exact hcm.adj.symm
      · exact c.col_adj hbu
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rfl
      · exact absurd hij (by simpa using hau)
      · exact absurd hij (by simpa using hau.symm)
      · rfl
    · refine ⟨0, hi0, δ, ?_, by simpa using hδ⟩
      simp only [show i ≠ 0 by omega, if_false]
      exact hbu
  obtain ⟨hA, hA', -⟩ := multifan_elementary hG 2 c b _ hcm.symm hF
  exact ⟨fun θ ha hu => hA' 0 (by omega) 1 (by omega) (by omega) θ (by simpa using ha)
    (by simpa using hu), fun θ hb hu => hA 1 (by omega) θ hb (by simpa using hu)⟩

/-- **L1.** `u` and `v` have no common missing colour. -/
theorem IsK4.not_free_u_v (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (θ : Fin G.maxDegree) (hu : c.IsFree u θ) :
    ¬ c.IsFree v θ := by
  intro hv
  set c' := c.setEdge θ h.adj_uv hu hv
  have hcm' : IsColMinus c' a b :=
    ⟨h.cm.adj, by
      rw [setEdge_col, updFun_of_ne _ (by have := h.au; have := h.av; tauto)]
      exact h.cm.uncol,
      fun x y hxy hne => extends_setEdge c θ h.adj_uv hu hv x y (h.cm.total x y hxy hne)⟩
  have hbu' : c'.col b u = some δ := by
    rw [setEdge_col, updFun_of_ne _ (by have := h.bu_ne; have := h.bv; tauto)]
    exact h.bu
  have hδ' : c'.IsFree a δ := (isFree_setEdge_of_ne c θ h.adj_uv hu hv h.au h.av δ).2 h.freeδ
  obtain ⟨hA, hB⟩ := fan_bau hG hcm' hbu' hδ' h.au
  have hγu : c'.IsFree u γ := isFree_setEdge_old c θ h.adj_uv hu hv h.uv
  rcases h.freeγ with hγ | hγ
  · exact hA γ ((isFree_setEdge_of_ne c θ h.adj_uv hu hv h.au h.av γ).2 hγ) hγu
  · exact hB γ ((isFree_setEdge_of_ne c θ h.adj_uv hu hv h.bu_ne h.bv γ).2 hγ) hγu

/-! ### Moving the uncoloured edge from `ab` to `bu` -/

/-- Colour `ab` with `δ = φ(bu)` and uncolour `bu`. -/
theorem exists_shift {k : ℕ} {c : PEC G (Fin k)} {a b u : V} {δ : Fin k}
    (hcm : IsColMinus c a b) (hbu : c.col b u = some δ) (hδa : c.IsFree a δ) (hau : a ≠ u) :
    ∃ ψ : PEC G (Fin k), IsColMinus ψ u b ∧ ψ.col a b = some δ ∧
      (∀ x y, ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → ¬ ((x = b ∧ y = u) ∨ (x = u ∧ y = b)) →
        ψ.col x y = c.col x y) ∧
      (∀ μ, ψ.IsFree b μ ↔ c.IsFree b μ) ∧ ψ.IsFree u δ ∧
      (∀ w, w ≠ a → w ≠ b → w ≠ u → ∀ μ, ψ.IsFree w μ ↔ c.IsFree w μ) := by
  have hab : a ≠ b := hcm.adj.ne
  have hbu' : b ≠ u := (c.col_adj hbu).ne
  have hb1 : (unsetEdge c b u).IsFree b δ := (isFree_unsetEdge_left c hbu' hbu δ).2 (Or.inl rfl)
  have ha1 : (unsetEdge c b u).IsFree a δ := (isFree_unsetEdge_of_ne c hab hau δ).2 hδa
  set ψ := (unsetEdge c b u).setEdge δ hcm.adj ha1 hb1
  have hcol : ∀ x y, ψ.col x y = if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then some δ else
      if (x = b ∧ y = u) ∨ (x = u ∧ y = b) then none else c.col x y := fun x y => rfl
  have hoff : ∀ x y, ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      ¬ ((x = b ∧ y = u) ∨ (x = u ∧ y = b)) → ψ.col x y = c.col x y := by
    intro x y h1 h2
    rw [hcol, if_neg h1, if_neg h2]
  have hδb : ¬ c.IsFree b δ := fun hb => hb u hbu
  refine ⟨ψ, ⟨(c.col_adj hbu).symm, ?_, ?_⟩, ?_, hoff, fun μ => ?_, ?_, ?_⟩
  · rw [hcol, if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩)]
  · intro x y hxy hne
    rw [hcol]
    split_ifs with h1 h2
    · exact Option.some_ne_none _
    · exact absurd (by rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]) hne
    · exact hcm.total x y hxy (fun he => h1 (by
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto))
  · rw [hcol, if_pos (Or.inl ⟨rfl, rfl⟩)]
  · constructor
    · intro h w hw
      by_cases hwu : w = u
      · subst hwu
        rw [hbu] at hw
        have := Option.some_injective _ hw
        subst this
        exact h a (by rw [hcol, if_pos (Or.inr ⟨rfl, rfl⟩)])
      by_cases hwa : w = a
      · subst hwa
        rw [c.col_symm, hcm.uncol] at hw
        cases hw
      exact h w (by rw [hoff b w (by tauto) (by tauto)]; exact hw)
    · intro h w hw
      by_cases hwu : w = u
      · subst hwu
        rw [hcol, if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)] at hw
        cases hw
      by_cases hwa : w = a
      · subst hwa
        rw [hcol, if_pos (Or.inr ⟨rfl, rfl⟩)] at hw
        have := Option.some_injective _ hw
        subst this
        exact hδb h
      exact h w (by rw [hoff b w (by tauto) (by tauto)] at hw; exact hw)
  · intro w hw
    by_cases hwb : w = b
    · subst hwb
      rw [hcol, if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩)] at hw
      cases hw
    rw [hoff u w (by tauto) (by tauto)] at hw
    rw [c.col_symm] at hbu
    exact hwb (c.col_proper hw hbu)
  · intro w hwa hwb hwu μ
    constructor <;> intro h x hx
    · exact h x (by rw [hoff w x (by tauto) (by tauto)]; exact hx)
    · rw [hoff w x (by tauto) (by tauto)] at hx
      exact h x hx

/-- **L2.** If `φ(uv)` is missing at `b`, then neither `φ(bu)` nor a colour missing at `b` is
missing at `v`. -/
theorem IsK4.type1 (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (hγb : c.IsFree b γ) :
    ¬ c.IsFree v δ ∧ ∀ θ, c.IsFree b θ → ¬ c.IsFree v θ := by
  obtain ⟨ψ, hcm, -, hoff, hb, hu, hw⟩ := exists_shift h.cm h.bu h.freeδ h.au
  have hψuv : ψ.col u v = some γ := by
    rw [hoff u v (by have := h.au; have := h.bu_ne; tauto)
      (by have := h.bu_ne; have := h.bv; tauto)]
    exact h.uv
  have hF : IsMultifan ψ u 2 (fun i => if i = 0 then b else v) := by
    refine ⟨by omega, by simp only [if_true]; exact hcm.uncol, fun i hi => ?_,
      fun i hi j hj hij => ?_, fun i hi0 hi => ?_⟩
    · split_ifs
      · exact h.adj_bu.symm
      · exact h.adj_uv
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rfl
      · exact absurd hij (by simpa using h.bv)
      · exact absurd hij (by simpa using h.bv.symm)
      · rfl
    · refine ⟨0, hi0, γ, ?_, by simpa using (hb γ).2 hγb⟩
      simp only [show i ≠ 0 by omega, if_false]
      exact hψuv
  obtain ⟨hA, hA', -⟩ := multifan_elementary hG 2 ψ u _ hcm hF
  have hv : ∀ μ, ψ.IsFree v μ ↔ c.IsFree v μ := hw v h.av.symm h.bv.symm h.uv_ne.symm
  exact ⟨fun hδ => hA 1 (by omega) δ hu (by simpa using (hv δ).2 hδ),
    fun θ hθ hθv => hA' 0 (by omega) 1 (by omega) (by omega) θ (by simpa using (hb θ).2 hθ)
      (by simpa using (hv θ).2 hθv)⟩

/-! ### Swapping the `a`–`b` chain -/

/-- **Redistribution.** For `θ` missing at `a` and `μ` missing at `b`, swapping the `(θ, μ)`-chain
through `a` and `b` moves `θ` to `b` and `μ` to `a`, keeps `φ̄(a) ∪ φ̄(b)` and the missing colours
of all other vertices, and changes edge colours only on that chain. -/
theorem IsColMinus.redistribute (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {θ μ : Fin G.maxDegree} (hθ : c.IsFree a θ) (hμ : c.IsFree b μ) :
    ∃ c' : PEC G (Fin G.maxDegree), IsColMinus c' a b ∧ c'.IsFree a μ ∧ c'.IsFree b θ ∧
      (∀ ε, ε ≠ θ → ε ≠ μ → (c'.IsFree a ε ↔ c.IsFree a ε) ∧ (c'.IsFree b ε ↔ c.IsFree b ε)) ∧
      (∀ ε, (c'.IsFree a ε ∨ c'.IsFree b ε) ↔ (c.IsFree a ε ∨ c.IsFree b ε)) ∧
      (∀ w, w ≠ a → w ≠ b → ∀ ε, c'.IsFree w ε ↔ c.IsFree w ε) ∧
      (∀ x y ε, c.col x y = some ε → ε ≠ θ → ε ≠ μ → c'.col x y = some ε) ∧
      (∀ y, c.col b y = some θ → c'.col b y = some μ) ∧
      (∀ x y ε, c.col x y = some ε → ¬ (c.kempeGraph θ μ).Reachable a x →
        c'.col x y = some ε) ∧
      (c.kempeGraph θ μ).Reachable a b := by
  obtain ⟨hdis, hlink⟩ := hcm.ab_facts hG
  have hab := hlink θ μ hθ hμ
  have hne : a ≠ b := hcm.adj.ne
  have hθμ : θ ≠ μ := fun he => hdis θ hθ (he ▸ hμ)
  have hfa : ∀ ε, (c.kempeSwap θ μ a).IsFree a ε ↔ c.IsFree a (Equiv.swap θ μ ε) :=
    isFree_kempeSwap_of_reachable c θ μ (Reachable.refl a)
  have hfb : ∀ ε, (c.kempeSwap θ μ a).IsFree b ε ↔ c.IsFree b (Equiv.swap θ μ ε) :=
    isFree_kempeSwap_of_reachable c θ μ hab
  refine ⟨c.kempeSwap θ μ a, hcm.kempeSwap θ μ a, by rw [hfa, Equiv.swap_apply_right]; exact hθ,
    by rw [hfb, Equiv.swap_apply_left]; exact hμ, fun ε h1 h2 => ⟨?_, ?_⟩, fun ε => ?_,
    fun w hwa hwb ε => isFree_kempeSwap_of_linked c hab (Or.inl hθ) (Or.inr hμ) hwa hwb hne ε,
    fun x y ε hxy h1 h2 => kempeSwap_col_of_ne c θ μ a x y hxy h1 h2, fun y hy => ?_,
    fun x y ε hxy hx => ?_, hab⟩
  · rw [hfa, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [hfb, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [hfa, hfb]
    by_cases h1 : ε = θ
    · subst h1
      rw [Equiv.swap_apply_left]
      exact ⟨fun _ => Or.inl hθ, fun _ => Or.inr hμ⟩
    by_cases h2 : ε = μ
    · subst h2
      rw [Equiv.swap_apply_right]
      exact ⟨fun _ => Or.inr hμ, fun _ => Or.inl hθ⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [kempeSwap_col, kempeSwapFun_of_reachable c θ μ hab y, hy]
    simp
  · rw [kempeSwap_col, kempeSwapFun_of_not_reachable c θ μ hx y, hxy]

/-! ### From `φ(uv)` missing at `a` to `φ(uv)` missing at `b` -/

/-- **Step 2.** If `φ(uv) = γ` is missing at `a` and `θ` is missing at `b` and at `v`, swapping the
`(γ, θ)`-chain at `v` recolours `uv` with `θ` and fixes `a`, `b` and `bu`. -/
theorem IsK4.step2 (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (hγa : c.IsFree a γ)
    {θ : Fin G.maxDegree} (hθb : c.IsFree b θ) (hθv : c.IsFree v θ) :
    ∃ c' : PEC G (Fin G.maxDegree), IsK4 c' a b u v δ θ ∧ c'.IsFree b θ ∧ c'.IsFree v γ ∧
      (∀ ε, ε ≠ γ → ε ≠ θ → (c'.IsFree v ε ↔ c.IsFree v ε)) ∧
      (∀ ε, c'.IsFree a ε ↔ c.IsFree a ε) ∧ (∀ ε, c'.IsFree b ε ↔ c.IsFree b ε) := by
  obtain ⟨hdis, hlink⟩ := h.cm.ab_facts hG
  have hab := hlink γ θ hγa hθb
  have hva : ¬ (c.kempeGraph γ θ).Reachable v a := fun r =>
    not_three_linked c h.ab h.av h.bv (Or.inl hγa) (Or.inr hθb) (Or.inr hθv) hab r.symm
  have hvb : ¬ (c.kempeGraph γ θ).Reachable v b := fun r => hva (r.trans hab.symm)
  have hδγ : δ ≠ γ := h.δ_ne_γ
  have hδθ : δ ≠ θ := fun he => hdis δ h.freeδ (he ▸ hθb)
  have hvu : (c.kempeGraph γ θ).Reachable v u :=
    (kempeGraph_adj_of_col (Or.inl (by rw [c.col_symm]; exact h.uv))).reachable
  have ha := isFree_kempeSwap_of_not_reachable c γ θ hva
  have hb := isFree_kempeSwap_of_not_reachable c γ θ hvb
  refine ⟨c.kempeSwap γ θ v, ⟨h.cm.kempeSwap γ θ v,
    kempeSwap_col_of_ne c γ θ v b u h.bu hδγ hδθ, ?_, (ha δ).2 h.freeδ, Or.inr ((hb θ).2 hθb),
    h.au, h.av, h.bv⟩, (hb θ).2 hθb, ?_, fun ε h1 h2 => kempeSwap_isFree_of_ne c γ θ v v h1 h2,
    ha, hb⟩
  · rw [kempeSwap_col, kempeSwapFun_of_reachable c γ θ hvu v, h.uv]
    simp
  · rw [isFree_kempeSwap_of_reachable c γ θ (Reachable.refl v), Equiv.swap_apply_left]
    exact hθv

/-! ### Part (b): at most one colour of `φ̄(a) ∪ φ̄(b)` is missing at `v` -/

/-! ### Part (a): `d(b) < Δ` or `d(u) < Δ` -/

/-- An end of the uncoloured edge of degree below `Δ` misses two colours. -/
theorem IsColMinus.two_free_right {c : PEC G (Fin G.maxDegree)} {a b : V} (hcm : IsColMinus c a b)
    (hdeg : G.degree b < G.maxDegree) : ∃ μ ν, μ ≠ ν ∧ c.IsFree b μ ∧ c.IsFree b ν := by
  have h1 := card_missing_add_colNbrs c b
  have h2 := hcm.card_colNbrs b
  simp only [or_true, if_true] at h2
  obtain ⟨μ, hμ, ν, hν, hne⟩ := one_lt_card.1 (show 1 < #(missing c b) by omega)
  exact ⟨μ, ν, hne, mem_missing.1 hμ, mem_missing.1 hν⟩

/-- Type 1 with a second colour missing at `b`: no colour of `Γ` is missing at `v`. -/
theorem IsK4.typeA1 (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (hγb : c.IsFree b γ)
    {μ : Fin G.maxDegree} (hμ : c.IsFree b μ) (hμγ : μ ≠ γ)
    {θ : Fin G.maxDegree} (hθ : c.IsFree a θ ∨ c.IsFree b θ) (hθv : c.IsFree v θ) : False := by
  obtain ⟨hδv, hbv⟩ := h.type1 hG hγb
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  have hθa : c.IsFree a θ := hθ.resolve_right fun hb => hbv θ hb hθv
  have hδθ : δ ≠ θ := fun he => hδv (he ▸ hθv)
  have hδμ : δ ≠ μ := fun he => hdis δ h.freeδ (he ▸ hμ)
  have hγθ : γ ≠ θ := fun he => h.not_free_v_γ (he ▸ hθv)
  obtain ⟨c', hcm', -, hθb', hinv, -, hw, hcol, -, -, -⟩ := h.cm.redistribute hG hθa hμ
  have hγb' : c'.IsFree b γ := ((hinv γ hγθ hμγ.symm).2).2 hγb
  have h' : IsK4 c' a b u v δ γ :=
    ⟨hcm', hcol b u δ h.bu hδθ hδμ, hcol u v γ h.uv hγθ hμγ.symm,
      ((hinv δ hδθ hδμ).1).2 h.freeδ, Or.inr hγb', h.au, h.av, h.bv⟩
  exact (h'.type1 hG hγb').2 θ hθb' ((hw v h.av.symm h.bv.symm θ).2 hθv)

/-- Type 0, `θ` missing at `b` and `v`, and a second colour missing at `b`: contradiction. -/
theorem IsK4.typeT0b (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ) (hγa : c.IsFree a γ)
    {θ : Fin G.maxDegree} (hθb : c.IsFree b θ) (hθv : c.IsFree v θ)
    {μ : Fin G.maxDegree} (hμ : c.IsFree b μ) (hμθ : μ ≠ θ) : False := by
  obtain ⟨c', h', hθb', hγv', -, ha', hb'⟩ := h.step2 hG hγa hθb hθv
  exact h'.typeA1 hG hθb' ((hb' μ).2 hμ) hμθ (Or.inl ((ha' γ).2 hγa)) hγv'

/-- **CCJS Lemma 2.4 (a), `d(b) < Δ`.** No colour missing at `a` or `b` is missing at `v`. -/
theorem IsK4.not_common_of_degree_b (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    {a b u v : V} {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ)
    (hdeg : G.degree b < G.maxDegree) {θ : Fin G.maxDegree} (hθ : c.IsFree a θ ∨ c.IsFree b θ)
    (hθv : c.IsFree v θ) : False := by
  obtain ⟨μ, ν, hμν, hμ, hν⟩ := h.cm.two_free_right hdeg
  obtain ⟨hdis, -⟩ := h.cm.ab_facts hG
  rcases h.freeγ with hγa | hγb
  · rcases hθ with hθa | hθb
    · obtain ⟨c', hcm', hμa', hθb', hinv, -, hw, hcol, hflip, -, -⟩ :=
        h.cm.redistribute hG hθa hμ
      have hγθ : γ ≠ θ := fun he => h.not_free_v_γ (he ▸ hθv)
      have hγμ : γ ≠ μ := fun he => hdis γ hγa (he ▸ hμ)
      have hνθ : ν ≠ θ := fun he => hdis θ hθa (he ▸ hν)
      have hbu : ∃ δ', c'.col b u = some δ' ∧ c'.IsFree a δ' := by
        by_cases hδθ : δ = θ
        · subst hδθ
          exact ⟨μ, hflip u h.bu, hμa'⟩
        · have hδμ : δ ≠ μ := fun he => hdis δ h.freeδ (he ▸ hμ)
          exact ⟨δ, hcol b u δ h.bu hδθ hδμ, ((hinv δ hδθ hδμ).1).2 h.freeδ⟩
      obtain ⟨δ', hbu', hδ'⟩ := hbu
      have hγa' : c'.IsFree a γ := ((hinv γ hγθ hγμ).1).2 hγa
      have h' : IsK4 c' a b u v δ' γ :=
        ⟨hcm', hbu', hcol u v γ h.uv hγθ hγμ, hδ', Or.inl hγa', h.au, h.av, h.bv⟩
      exact h'.typeT0b hG hγa' hθb' ((hw v h.av.symm h.bv.symm θ).2 hθv)
        (((hinv ν hνθ hμν.symm).2).2 hν) hνθ
    · by_cases hμθ : μ = θ
      · exact h.typeT0b hG hγa hθb hθv hν (fun he => hμν (hμθ.trans he.symm))
      · exact h.typeT0b hG hγa hθb hθv hμ hμθ
  · by_cases hμγ : μ = γ
    · exact h.typeA1 hG hγb hν (fun he => hμν (hμγ.trans he.symm)) hθ hθv
    · exact h.typeA1 hG hγb hμ hμγ hθ hθv

/-- **CCJS Lemma 2.4 (a), `d(u) < Δ`** (via Kierstead's lemma). -/
theorem IsK4.not_common_of_degree_u (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)}
    {a b u v : V} {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ)
    (hdeg : G.degree u < G.maxDegree) {θ : Fin G.maxDegree} (hθ : c.IsFree a θ ∨ c.IsFree b θ)
    (hθv : c.IsFree v θ) : False := by
  let y : ℕ → V := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then u else v
  have y0 : y 0 = a := rfl
  have y1 : y 1 = b := rfl
  have y2 : y 2 = u := rfl
  have y3 : y 3 = v := rfl
  have hab := h.ab
  have hau := h.au
  have hav := h.av
  have hbu := h.bu_ne
  have hbv := h.bv
  have huv := h.uv_ne
  have hK : IsKierstead c 4 y := by
    refine ⟨by omega, by rw [y0, y1]; exact h.cm.uncol, fun i hi => ?_, fun i hi j hj hij => ?_,
      fun i h1 hi => ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact h.cm.adj
      · exact h.adj_bu
      · exact h.adj_uv
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        first
          | rfl
          | (rw [y0, y1] at hij; exact absurd hij hab)
          | (rw [y0, y2] at hij; exact absurd hij hau)
          | (rw [y0, y3] at hij; exact absurd hij hav)
          | (rw [y1, y0] at hij; exact absurd hij hab.symm)
          | (rw [y1, y2] at hij; exact absurd hij hbu)
          | (rw [y1, y3] at hij; exact absurd hij hbv)
          | (rw [y2, y0] at hij; exact absurd hij hau.symm)
          | (rw [y2, y1] at hij; exact absurd hij hbu.symm)
          | (rw [y2, y3] at hij; exact absurd hij huv)
          | (rw [y3, y0] at hij; exact absurd hij hav.symm)
          | (rw [y3, y1] at hij; exact absurd hij hbv.symm)
          | (rw [y3, y2] at hij; exact absurd hij huv.symm)
    · rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · exact ⟨0, by omega, δ, by rw [y1, y2]; exact h.bu, by rw [y0]; exact h.freeδ⟩
      · rcases h.freeγ with hγ | hγ
        · exact ⟨0, by omega, γ, by rw [y2, y3]; exact h.uv, by rw [y0]; exact hγ⟩
        · exact ⟨1, by omega, γ, by rw [y2, y3]; exact h.uv, by rw [y1]; exact hγ⟩
  have hd : ∀ m, 2 ≤ m → m + 1 < 4 → G.degree (y m) < G.maxDegree := by
    intro m h1 h2
    rcases (by omega : m = 2) with rfl
    rw [y2]
    exact hdeg
  have hcm : IsColMinus c (y 0) (y 1) := by rw [y0, y1]; exact h.cm
  have hE := kierstead_elementary hG 4 c y hcm hK hd
  rcases hθ with hθa | hθb
  · exact hE 0 3 (by omega) (by omega) θ (by rw [y0]; exact hθa) (by rw [y3]; exact hθv)
  · exact hE 1 3 (by omega) (by omega) θ (by rw [y1]; exact hθb) (by rw [y3]; exact hθv)

/-- **CCJS Lemma 2.4 (a).** If `d(b) < Δ` or `d(u) < Δ`, the Kierstead path `a b u v` is
elementary. -/
theorem IsK4.elementary (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b u v : V}
    {δ γ : Fin G.maxDegree} (h : IsK4 c a b u v δ γ)
    (hdeg : G.degree b < G.maxDegree ∨ G.degree u < G.maxDegree) :
    Elementary c {a, b, u, v} := by
  obtain ⟨pab, -⟩ := h.cm.ab_facts hG
  obtain ⟨pau, pbu⟩ := fan_bau hG h.cm h.bu h.freeδ h.au
  have puv : ∀ θ, c.IsFree u θ → ¬ c.IsFree v θ := h.not_free_u_v hG
  have pv : ∀ θ, c.IsFree a θ ∨ c.IsFree b θ → ¬ c.IsFree v θ := fun θ hθ hθv => by
    rcases hdeg with hd | hd
    · exact h.not_common_of_degree_b hG hd hθ hθv
    · exact h.not_common_of_degree_u hG hd hθ hθv
  have pav : ∀ θ, c.IsFree a θ → ¬ c.IsFree v θ := fun θ hθ => pv θ (Or.inl hθ)
  have pbv : ∀ θ, c.IsFree b θ → ¬ c.IsFree v θ := fun θ hθ => pv θ (Or.inr hθ)
  intro x hx y hy hxy θ h1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
      | exact hxy rfl
      | exact pab θ h1 h2 | exact pab θ h2 h1
      | exact pau θ h1 h2 | exact pau θ h2 h1
      | exact pbu θ h1 h2 | exact pbu θ h2 h1
      | exact puv θ h1 h2 | exact puv θ h2 h1
      | exact pav θ h1 h2 | exact pav θ h2 h1
      | exact pbv θ h1 h2 | exact pbv θ h2 h1

end Overfull
-- ===== source: jt-overfull-critical-graphs/Overfull/KempeTools.lean =====
/-
-/

/-!
# Kempe-chain tools for the fork lemma

* `A c a b θ`: `θ` is missing at `a` or at `b`.
* Chains of a vertex missing both colours are trivial (`eq_of_reachable_of_free_both`).
* Swapping the chain of a vertex `w ∉ {a, b}` that misses `θ` or `η`, with `θ, η ∈ A`, keeps the
  missing colours of `a` and `b` (`kempeSwap_keeps_ab`).
* `kempeSwapCompl c θ η w`: exchange `θ` and `η` on every `(θ, η)`-chain except the one of `w`
  (`switch the colours on all other chains`).
-/

namespace Overfull

open LeanPool.Vizing LeanPool.Vizing.PEC SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `θ` belongs to `A(φ) = φ̄(a) ∪ φ̄(b)`. -/
def InA {k : ℕ} (c : PEC G (Fin k)) (a b : V) (θ : Fin k) : Prop := c.IsFree a θ ∨ c.IsFree b θ

/-- A vertex missing both colours is alone in its Kempe chain. -/
theorem eq_of_reachable_of_free_both {k : ℕ} (c : PEC G (Fin k)) {θ η : Fin k} {w x : V}
    (hθ : c.IsFree w θ) (hη : c.IsFree w η) (h : (c.kempeGraph θ η).Reachable w x) : x = w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ =>
    exfalso
    rcases hadj.2 with h | h
    · exact hθ _ h
    · exact hη _ h

/-- The chain of a vertex `w ∉ {a, b}` missing `θ` or `η` (`θ, η ∈ A`) does not contain `a` or
`b`, unless that vertex misses neither colour. -/
theorem chain_avoids_ab (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {θ η : Fin G.maxDegree} (hθ : InA c a b θ) (hη : InA c a b η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwa : w ≠ a) (hwb : w ≠ b) {z : V}
    (hz : z = a ∨ z = b) :
    ¬ (c.kempeGraph θ η).Reachable w z ∨ (¬ c.IsFree z θ ∧ ¬ c.IsFree z η) := by
  obtain ⟨hdis, hlink⟩ := hcm.ab_facts hG
  have hab := hcm.adj.ne
  -- both colours on the same side: that end is isolated, the other misses neither
  have same : ∀ {p q : V}, (p = a ∧ q = b ∨ p = b ∧ q = a) → c.IsFree p θ → c.IsFree p η →
      ¬ (c.kempeGraph θ η).Reachable w z ∨ (¬ c.IsFree z θ ∧ ¬ c.IsFree z η) := by
    intro p q hpq hpθ hpη
    have hqθ : ¬ c.IsFree q θ := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdis θ hpθ
      · exact fun h => hdis θ h hpθ
    have hqη : ¬ c.IsFree q η := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdis η hpη
      · exact fun h => hdis η h hpη
    by_cases hzp : z = p
    · subst hzp
      refine Or.inl fun r => ?_
      have := eq_of_reachable_of_free_both c hpθ hpη r.symm
      rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hwa this
      · exact hwb this
    · have hzq : z = q := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      subst hzq
      exact Or.inr ⟨hqθ, hqη⟩
  -- colours on different sides: `a` and `b` are linked, so `w` is not with them
  have split : (c.kempeGraph θ η).Reachable a b →
      (c.IsFree a θ ∨ c.IsFree a η) → (c.IsFree b θ ∨ c.IsFree b η) →
      ¬ (c.kempeGraph θ η).Reachable w z ∨ (¬ c.IsFree z θ ∧ ¬ c.IsFree z η) := by
    intro hl ha hb
    refine Or.inl fun r => ?_
    rcases hz with rfl | rfl
    · exact not_three_linked c hab hwa.symm hwb.symm ha hb hw hl r.symm
    · exact not_three_linked c hab hwa.symm hwb.symm ha hb hw hl (hl.trans r.symm)
  rcases hθ with hθa | hθb <;> rcases hη with hηa | hηb
  · exact same (Or.inl ⟨rfl, rfl⟩) hθa hηa
  · exact split (hlink θ η hθa hηb) (Or.inl hθa) (Or.inr hηb)
  · have hl := hlink η θ hηa hθb
    rw [kempeGraph_comm] at hl
    exact split hl (Or.inr hηa) (Or.inl hθb)
  · exact same (Or.inr ⟨rfl, rfl⟩) hθb hηb

/-- At a vertex missing neither colour, a Kempe swap keeps the missing colours. -/
theorem isFree_kempeSwap_of_neither {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) (w : V) {z : V}
    (hθ : ¬ c.IsFree z θ) (hη : ¬ c.IsFree z η) (ε : Fin k) :
    (c.kempeSwap θ η w).IsFree z ε ↔ c.IsFree z ε := by
  by_cases hr : (c.kempeGraph θ η).Reachable w z
  · rw [isFree_kempeSwap_of_reachable c θ η hr]
    by_cases h1 : ε = θ
    · subst h1
      rw [Equiv.swap_apply_left]
      exact ⟨fun h => absurd h hη, fun h => absurd h hθ⟩
    by_cases h2 : ε = η
    · subst h2
      rw [Equiv.swap_apply_right]
      exact ⟨fun h => absurd h hθ, fun h => absurd h hη⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · exact isFree_kempeSwap_of_not_reachable c θ η hr ε

/-- Swapping the chain of `w ∉ {a, b}` (missing `θ` or `η`, both in `A`) keeps the missing colours
of `a` and `b`. -/
theorem kempeSwap_keeps_ab (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {θ η : Fin G.maxDegree} (hθ : InA c a b θ) (hη : InA c a b η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwa : w ≠ a) (hwb : w ≠ b) {z : V}
    (hz : z = a ∨ z = b) (ε : Fin G.maxDegree) :
    (c.kempeSwap θ η w).IsFree z ε ↔ c.IsFree z ε := by
  rcases chain_avoids_ab hG hcm hθ hη hw hwa hwb hz with h | ⟨h1, h2⟩
  · exact isFree_kempeSwap_of_not_reachable c θ η h ε
  · exact isFree_kempeSwap_of_neither c θ η w h1 h2 ε

theorem inA_kempeSwap_keeps (hG : IsClassTwo G) {c : PEC G (Fin G.maxDegree)} {a b : V}
    (hcm : IsColMinus c a b) {θ η : Fin G.maxDegree} (hθ : InA c a b θ) (hη : InA c a b η)
    {w : V} (hw : c.IsFree w θ ∨ c.IsFree w η) (hwa : w ≠ a) (hwb : w ≠ b) (ε : Fin G.maxDegree) :
    InA (c.kempeSwap θ η w) a b ε ↔ InA c a b ε := by
  unfold InA
  rw [kempeSwap_keeps_ab hG hcm hθ hη hw hwa hwb (Or.inl rfl),
    kempeSwap_keeps_ab hG hcm hθ hη hw hwa hwb (Or.inr rfl)]

/-! ### Permuting colours -/

/-- Rename the colours by a permutation. -/
def permCol {k : ℕ} (c : PEC G (Fin k)) (σ : Equiv.Perm (Fin k)) : PEC G (Fin k) where
  col x y := (c.col x y).map σ
  col_symm x y := by rw [c.col_symm]
  col_adj := fun {x y γ} h => by
    cases hc : c.col x y with
    | none => rw [hc] at h; cases h
    | some ε => exact c.col_adj hc
  col_proper := fun {x y z γ} h1 h2 => by
    cases hc1 : c.col x y with
    | none => rw [hc1] at h1; cases h1
    | some ε₁ =>
      cases hc2 : c.col x z with
      | none => rw [hc2] at h2; cases h2
      | some ε₂ =>
        rw [hc1] at h1
        rw [hc2] at h2
        simp only [Option.map_some, Option.some.injEq] at h1 h2
        have : ε₁ = ε₂ := σ.injective (h1.trans h2.symm)
        subst this
        exact c.col_proper hc1 hc2

theorem permCol_col {k : ℕ} (c : PEC G (Fin k)) (σ : Equiv.Perm (Fin k)) (x y : V) :
    (permCol c σ).col x y = (c.col x y).map σ := rfl

theorem isFree_permCol {k : ℕ} (c : PEC G (Fin k)) (σ : Equiv.Perm (Fin k)) (v : V)
    (ε : Fin k) : (permCol c σ).IsFree v ε ↔ c.IsFree v (σ.symm ε) := by
  constructor
  · intro h x hx
    refine h x ?_
    rw [permCol_col, hx]
    simp
  · intro h x hx
    rw [permCol_col] at hx
    cases hc : c.col v x with
    | none => rw [hc] at hx; cases hx
    | some ζ =>
      rw [hc] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      refine h x ?_
      rw [hc, ← hx]
      simp

theorem kempeGraph_permCol_swap {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) :
    (permCol c (Equiv.swap θ η)).kempeGraph θ η = c.kempeGraph θ η := by
  ext x y
  simp only [kempeGraph_adj, permCol_col]
  constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, ?_⟩
  · cases hc : c.col x y with
    | none => rw [hc] at h; simp at h
    | some ζ =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rcases h with h | h
      · right
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
        rw [h]
      · left
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        rw [h]
  · rcases h with h | h <;> rw [h] <;> simp

theorem IsColMinus.permCol {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (σ : Equiv.Perm (Fin k)) : IsColMinus (permCol c σ) a b :=
  ⟨hcm.adj, by rw [permCol_col, hcm.uncol]; rfl, fun x y hxy hne => by
    rw [permCol_col]
    have := hcm.total x y hxy hne
    cases hc : c.col x y with
    | none => exact absurd hc this
    | some ζ => simp⟩

/-! ### Switching two colours on all chains but one -/

/-- Exchange `θ` and `η` on every `(θ, η)`-chain except the chain of `w`. -/
noncomputable def kempeSwapCompl {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) (w : V) :
    PEC G (Fin k) :=
  (permCol c (Equiv.swap θ η)).kempeSwap θ η w

theorem kempeSwapCompl_col_of_reachable {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) {w x : V}
    (hx : (c.kempeGraph θ η).Reachable w x) (y : V) :
    (kempeSwapCompl c θ η w).col x y = c.col x y := by
  unfold kempeSwapCompl
  rw [← kempeGraph_permCol_swap c θ η] at hx
  rw [kempeSwap_col, kempeSwapFun_of_reachable _ θ η hx y, permCol_col, Option.map_map]
  cases c.col x y <;> simp

theorem kempeSwapCompl_col_of_not_reachable {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k)
    {w x : V} (hx : ¬ (c.kempeGraph θ η).Reachable w x) (y : V) :
    (kempeSwapCompl c θ η w).col x y = (c.col x y).map (Equiv.swap θ η) := by
  unfold kempeSwapCompl
  rw [← kempeGraph_permCol_swap c θ η] at hx
  rw [kempeSwap_col, kempeSwapFun_of_not_reachable _ θ η hx y, permCol_col]

theorem kempeSwapCompl_isFree_of_reachable {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k) {w v : V}
    (hv : (c.kempeGraph θ η).Reachable w v) (ε : Fin k) :
    (kempeSwapCompl c θ η w).IsFree v ε ↔ c.IsFree v ε := by
  unfold kempeSwapCompl
  rw [← kempeGraph_permCol_swap c θ η] at hv
  rw [isFree_kempeSwap_of_reachable _ θ η hv, isFree_permCol, Equiv.symm_swap,
    Equiv.swap_apply_self]

theorem kempeSwapCompl_isFree_of_not_reachable {k : ℕ} (c : PEC G (Fin k)) (θ η : Fin k)
    {w v : V} (hv : ¬ (c.kempeGraph θ η).Reachable w v) (ε : Fin k) :
    (kempeSwapCompl c θ η w).IsFree v ε ↔ c.IsFree v (Equiv.swap θ η ε) := by
  unfold kempeSwapCompl
  rw [← kempeGraph_permCol_swap c θ η] at hv
  rw [isFree_kempeSwap_of_not_reachable _ θ η hv, isFree_permCol, Equiv.symm_swap]

theorem IsColMinus.kempeSwapCompl {k : ℕ} {c : PEC G (Fin k)} {a b : V} (hcm : IsColMinus c a b)
    (θ η : Fin k) (w : V) : IsColMinus (kempeSwapCompl c θ η w) a b :=
  (hcm.permCol (Equiv.swap θ η)).kempeSwap θ η w

end Overfull
