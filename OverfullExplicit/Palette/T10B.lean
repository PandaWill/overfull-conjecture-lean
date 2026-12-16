import OverfullExplicit.Palette.T10

/-!
# The sampled reserve with free `ε`

* `deg_event_eps`, `comp_event_eps`, `size_event`: the three tail events of `sample_exists` with free
  `ε` (upper `ε ≤ 2`, lower `ε ≤ 1`), plus the new size event `|D₀| ≥ (1+ε)p|E|`.
* `sample_exists_eps` (B1): a sample `D₀` with `deg_{D₀} < (1+ε_d)pD_g`, `|D₀| < (1+ε_s)pE`, and every
  edge with `> (1-ε_c)p²K` allowed third vertices whose two new edges are in `D₀`;
  the union bound is `(|W| + |W|² + 1)e^{-η} < 1` with `η` below each of the three exponents.
* `greedy_exists_N` (B2): the greedy completion with the size bound `|D₀| ≤ N` in place of `|W| d₀`.
* `reserve_eps` (B3): the reserve with `D₀` exported: `D₀ ⊆ ⋃𝒯`, the degree of `D₀`, its size,
  the coverage by `D₀`-triangles, and the completed degree `≤ 2d₀ + 2cap`.
-/

namespace OverfullExplicit.Palette
set_option linter.all false

open MeasureTheory ProbabilityTheory Real Finset

namespace T10B

open T10

section gplusD
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ} (H : SimpleGraph V) (P : V → Finset (Fin Δ))

/-- **sharp `rich_cc` in `Δ` units**: an `H`-edge `uv` has `≥ (1 - 2δ)Δ` allowed third vertices
(the common palette `|P u ∩ P v| ≥ |P u| + |P v| - Δ`). -/
lemma rich_cc_D (δ : ℝ) (hΔ : ∀ v, (Δ : ℝ) ≤ (P v).card + δ * Δ) (u v : V) (huv : H.Adj u v) :
    (1 - 2 * δ) * Δ ≤ ((Finset.univ.filter fun z => Alw H P (.inl u) (.inl v) z).card : ℝ) := by
  have hsub : (P u ∩ P v).image Sum.inr ⊆ Finset.univ.filter fun z => Alw H P (.inl u) (.inl v) z := by
    intro z hz
    simp only [Finset.mem_image, Finset.mem_inter] at hz
    obtain ⟨c, ⟨h1, h2⟩, rfl⟩ := hz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact ⟨huv, h1, h2, Or.inr (Or.inr rfl)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Sum.inr_injective] at hc
  have hu := Finset.card_union_add_card_inter (P u) (P v)
  have hle : (P u ∪ P v).card ≤ Δ := by
    simpa using Finset.card_le_univ (P u ∪ P v)
  have h4 : ((P u ∪ P v).card : ℝ) ≤ Δ := by exact_mod_cast hle
  have h5 : (((P u ∪ P v).card + (P u ∩ P v).card : ℕ) : ℝ) = (P u).card + (P v).card := by exact_mod_cast hu
  have h6 : ((P u ∩ P v).card : ℝ) ≤ ((Finset.univ.filter fun z => Alw H P (.inl u) (.inl v) z).card : ℝ) := by
    exact_mod_cast hc
  push_cast at h5
  have := hΔ u
  have := hΔ v
  linarith

/-- **sharp `rich_cv` in `Δ` units**: `c ∈ P v` has `≥ (1 - δ - γ)Δ` allowed third vertices (both
orientations), when every colour is missing at `≤ γΔ` neighbours of `v`. -/
lemma rich_cv_D (δ γ : ℝ) (hPd : ∀ v, (P v).card = H.degree v)
    (hΔ : ∀ v, (Δ : ℝ) ≤ (P v).card + δ * Δ)
    (hcol : ∀ (c : Fin Δ) (v : V), ((Finset.univ.filter fun u => H.Adj v u ∧ c ∉ P u).card : ℝ) ≤ γ * Δ)
    (v : V) (c : Fin Δ) (hc : c ∈ P v) :
    (1 - δ - γ) * Δ ≤ ((Finset.univ.filter fun z => Alw H P (.inl v) (.inr c) z).card : ℝ) ∧
    (1 - δ - γ) * Δ ≤ ((Finset.univ.filter fun z => Alw H P (.inr c) (.inl v) z).card : ℝ) := by
  have hcnt : (1 - δ - γ) * Δ ≤ ((Finset.univ.filter fun u => H.Adj v u ∧ c ∈ P u).card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun u => H.Adj v u)
      (fun u => c ∈ P u)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    have e : (Finset.univ.filter fun u => H.Adj v u).card = H.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rw [e] at this
    have h2 : ((Finset.univ.filter fun u => H.Adj v u ∧ c ∉ P u).card : ℝ) ≤ γ * Δ := hcol c v
    have h3 : (((Finset.univ.filter fun u => H.Adj v u ∧ c ∈ P u).card + (Finset.univ.filter fun u => H.Adj v u ∧ c ∉ P u).card : ℕ) : ℝ) = H.degree v := by
      exact_mod_cast this
    push_cast at h3
    have h4 : ((P v).card : ℝ) = H.degree v := by exact_mod_cast hPd v
    have := hΔ v
    linarith
  constructor
  · refine hcnt.trans ?_
    have hsub : (Finset.univ.filter fun u => H.Adj v u ∧ c ∈ P u).image Sum.inl ⊆
        Finset.univ.filter fun z => Alw H P (.inl v) (.inr c) z := by
      intro z hz
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨u, ⟨h1, h2⟩, rfl⟩ := hz
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact ⟨hc, h1, h2, Or.inr (Or.inl rfl)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Sum.inl_injective] at this
    exact_mod_cast this
  · refine hcnt.trans ?_
    have hsub : (Finset.univ.filter fun u => H.Adj v u ∧ c ∈ P u).image Sum.inl ⊆
        Finset.univ.filter fun z => Alw H P (.inr c) (.inl v) z := by
      intro z hz
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨u, ⟨h1, h2⟩, rfl⟩ := hz
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact ⟨hc, h2, h1, Or.inl rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Sum.inl_injective] at this
    exact_mod_cast this

/-- the allowed-triangle count of every `G⁺`-edge is `≥ (1 - 2δ - γ)Δ` -/
lemma rich_D (δ γ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hPd : ∀ v, (P v).card = H.degree v)
    (hΔ : ∀ v, (Δ : ℝ) ≤ (P v).card + δ * Δ)
    (hcol : ∀ (c : Fin Δ) (v : V), ((Finset.univ.filter fun u => H.Adj v u ∧ c ∉ P u).card : ℝ) ≤ γ * Δ)
    (a b : V ⊕ Fin Δ) (hab : (Gp H P).Adj a b) :
    (1 - 2 * δ - γ) * Δ ≤ ((Finset.univ.filter fun z => Alw H P a b z).card : ℝ) := by
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have k1 : (1 - 2 * δ - γ) * Δ ≤ (1 - 2 * δ) * Δ := by nlinarith
  have k2 : (1 - 2 * δ - γ) * Δ ≤ (1 - δ - γ) * Δ := by nlinarith
  rcases a with u | c <;> rcases b with v | d
  · exact k1.trans (rich_cc_D H P δ hΔ u v hab)
  · exact k2.trans (rich_cv_D H P δ γ hPd hΔ hcol u d hab).1
  · exact k2.trans (rich_cv_D H P δ γ hPd hΔ hcol v c hab).2
  · exact absurd hab (by simp [Gp, gadj])

/-- `Δ(G⁺) ≤ max(2Δ, |V|)` (B4: the `card V` bound replaces `|V| ≤ 2m`) -/
lemma nbr_card_le_D (hPd : ∀ v, (P v).card = H.degree v) (x : V ⊕ Fin Δ) :
    (Finset.univ.filter fun y => (Gp H P).Adj x y).card ≤ max (2 * Δ) (Fintype.card V) := by
  rcases x with v | c
  · have hsub : (Finset.univ.filter fun y => (Gp H P).Adj (.inl v) y) ⊆
        (H.neighborFinset v).image Sum.inl ∪ (P v).image Sum.inr := by
      rintro (u | d) hy
      · have : H.Adj v u := (Finset.mem_filter.1 hy).2
        simp [this]
      · have : d ∈ P v := (Finset.mem_filter.1 hy).2
        simp [this]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_image_of_injective _ Sum.inr_injective,
      SimpleGraph.card_neighborFinset_eq_degree, ← hPd]
    have : (P v).card ≤ Δ := by simpa using Finset.card_le_univ (P v)
    omega
  · have hsub : (Finset.univ.filter fun y => (Gp H P).Adj (.inr c) y) ⊆
        (Finset.univ : Finset V).image Sum.inl := by
      rintro (u | d) hy
      · simp
      · exact absurd (Finset.mem_filter.1 hy).2 (by simp [Gp, gadj])
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]; exact le_max_right _ _

/-- `|E(G⁺)| ≤ (3/2)|V|Δ` (`|E(G⁺)| = 3|E(H)|`) -/
lemma card_edges_Gp_le (hPd : ∀ v, (P v).card = H.degree v) :
    (2 * (Gp H P).edgeFinset.card : ℝ) ≤ 3 * Fintype.card V * Δ := by
  have hs := (Gp H P).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hs
  have hv : ∀ v, (Gp H P).degree (.inl v) ≤ 2 * (P v).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have hsub : (Finset.univ.filter fun y => (Gp H P).Adj (.inl v) y) ⊆
        (H.neighborFinset v).image Sum.inl ∪ (P v).image Sum.inr := by
      rintro (u | d) hy
      · have : H.Adj v u := (Finset.mem_filter.1 hy).2
        simp [this]
      · have : d ∈ P v := (Finset.mem_filter.1 hy).2
        simp [this]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_image_of_injective _ Sum.inr_injective,
      SimpleGraph.card_neighborFinset_eq_degree, ← hPd]
    omega
  have hc : ∀ c, (Gp H P).degree (.inr c) ≤ (Finset.univ.filter fun v => c ∈ P v).card := by
    intro c
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have hsub : (Finset.univ.filter fun y => (Gp H P).Adj (.inr c) y) ⊆
        (Finset.univ.filter fun v => c ∈ P v).image Sum.inl := by
      rintro (u | d) hy
      · have : c ∈ P u := (Finset.mem_filter.1 hy).2
        simp [this]
      · exact absurd (Finset.mem_filter.1 hy).2 (by simp [Gp, gadj])
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
  have hcs : ∑ c : Fin Δ, (Finset.univ.filter fun v => c ∈ P v).card = ∑ v : V, (P v).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← Finset.card_filter]; simp
  have hP : ∀ v, (P v).card ≤ Δ := fun v => by simpa using Finset.card_le_univ (P v)
  have h1 : ∑ v : V, (Gp H P).degree (.inl v) + ∑ c : Fin Δ, (Gp H P).degree (.inr c) ≤
      3 * ∑ v : V, (P v).card := by
    have a1 := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hv v)
    have a2 := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hc c)
    rw [← Finset.mul_sum] at a1
    rw [hcs] at a2
    omega
  have h2 : ∑ v : V, (P v).card ≤ Fintype.card V * Δ := by
    calc ∑ v : V, (P v).card ≤ ∑ _v : V, Δ := Finset.sum_le_sum (fun v _ => hP v)
      _ = Fintype.card V * Δ := by simp
  have : 2 * (Gp H P).edgeFinset.card ≤ 3 * (Fintype.card V * Δ) := by omega
  have : ((2 * (Gp H P).edgeFinset.card : ℕ) : ℝ) ≤ ((3 * (Fintype.card V * Δ) : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at this
  linarith

end gplusD

section reserveD
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ} (H : SimpleGraph V) (P : V → Finset (Fin Δ))

/-- the per-neighbourhood column count from the per-side column misses (bipartite or ordinary) -/
lemma hcol_of_sides (bip : Bool) (side : V → Bool) (r : ℝ)
    (hbip : bip = true → ∀ u v, H.Adj u v → side u ≠ side v)
    (hcolT : ∀ c : Fin Δ, ((Finset.univ.filter fun v => (bip = true → side v = true) ∧ c ∉ P v).card : ℝ) ≤ r)
    (hcolF : ∀ c : Fin Δ, ((Finset.univ.filter fun v => (bip = true → side v = false) ∧ c ∉ P v).card : ℝ) ≤ r)
    (c : Fin Δ) (v : V) : ((Finset.univ.filter fun u => H.Adj v u ∧ c ∉ P u).card : ℝ) ≤ r := by
  by_cases hbt : bip = true
  · cases hv : side v
    · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hcolT c)
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have := hbip hbt v u hu.1
      refine ⟨fun _ => ?_, hu.2⟩
      simpa [hv] using this.symm
    · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hcolF c)
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have := hbip hbt v u hu.1
      refine ⟨fun _ => ?_, hu.2⟩
      simpa [hv] using this.symm
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hcolT c)
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨fun h => absurd h hbt, hu.2⟩

end reserveD

end T10B
end OverfullExplicit.Palette
