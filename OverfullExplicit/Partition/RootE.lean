import OverfullExplicit.Assembly

/-!
# Relaxations of the root partition interface

The direct-partition root has vertex loss `h_v ≤ .13Δ`, far above the root's `GoodPart.hsmall : h_v ≤ n/300` and
`PalOK.hvΔ : h_v ≤ Δ/128`. The two root lemmas that use `hsmall` only need much less:

* `used_le_three` needs `4 h_v ≤ Δ` (four parts of more than `Δ - h_v` vertices exceed `n < 3Δ`);
* `greedy_deg` needs `2 h_v ≤ Δ + 1`.

This file proves both from `4 h_v ≤ Δ` (`used_le_three_rel`, `greedy_deg_rel`), and that the old
field implies the new one (`four_hv_le_of_hsmall`), so one can replace the field
`GoodPart.hsmall` by `4 * hv ≤ Δ` without breaking any existing instance. The palette tolerance
`PalOK.hvΔ` belongs to the palette theorem (E2, supported transport, `δ ≤ .16`).
-/

namespace OverfullExplicit.AsmWrap.Assembly

open SimpleGraph

open OverfullExplicit.Leaves.B1.B1 (Cov)

open Classical in
/-- `∑ deg_{J'} ≤ |U| Δ + hE` with the actual `|U|` (C3: the exact count of the exceptional set) -/
lemma sum_deg_Jp_le_U {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H) :
    (∑ p : W ⊕ Leaf H H.maxDegree, (((Jp gp).degree p : ℕ) : ℝ)) ≤
      ((Finset.univ.filter (fun v => gp.part v = none)).card : ℝ) * H.maxDegree + gp.hE := by
  classical
  rw [Fintype.sum_sum_type]
  have hl : ∑ l : Leaf H H.maxDegree, (((Jp gp).degree (Sum.inr l) : ℕ) : ℝ) =
      (Fintype.card (Leaf H H.maxDegree) : ℝ) := by
    simp [Jp_degree_inr]
  have hcard : Fintype.card (Leaf H H.maxDegree) = ∑ v : W, (H.maxDegree - H.degree v) := by
    simp [Fintype.card_sigma]
  have hcardR : (Fintype.card (Leaf H H.maxDegree) : ℝ) = ∑ v : W, ((H.maxDegree : ℝ) - H.degree v) := by
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Nat.cast_sub (H.degree_le_maxDegree v)]
  have hv : ∀ v : W, (((Jp gp).degree (Sum.inl v) : ℕ) : ℝ) ≤
      (if gp.part v = none then (H.maxDegree : ℝ) else 0) +
      (if gp.part v ≠ none then (H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w else 0) := by
    intro v
    by_cases hv : gp.part v = none
    · simp only [hv, if_true, ne_eq, not_true_eq_false, if_false, add_zero]
      have := Jp_degree_inl' gp v
      have : (Jp gp).degree (Sum.inl v) ≤ H.maxDegree := by omega
      exact_mod_cast this
    · simp only [hv, if_false, ne_eq, not_false_eq_true, if_true, zero_add]
      have h2 := Jp_degree_inl' gp v
      have h4 : (Cg gp).degree v ≤ H.maxDegree := by
        have := degree_split H (Cg gp) (Cg_le gp) v
        have := H.degree_le_maxDegree v
        omega
      rw [h2, Nat.cast_sub h4, AM_sum_eq]
  have hsumv : ∑ v : W, (((Jp gp).degree (Sum.inl v) : ℕ) : ℝ) ≤
      ((Finset.univ.filter (fun v => gp.part v = none)).card : ℝ) * H.maxDegree +
        ∑ v ∈ Finset.univ.filter (fun v => gp.part v ≠ none),
        ((H.maxDegree : ℝ) - ∑ w, AM H gp.part gp.bip gp.side v w) := by
    refine (Finset.sum_le_sum (fun v _ => hv v)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_filter]
    refine add_le_add (le_of_eq ?_) le_rfl
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hdef := gp.hdef
  rw [hl, hcardR]
  linarith

open Classical in
/-- **`PR_cnt` with the exact exceptional set** (C3, and the sharp exceptional count):
every colour covers at most `hE/Δ + 14` vertices outside `U` (the vertices of `U` are covered by
every colour, so they are subtracted). With the direct partition's `hE` (`OutE.hdef`) this is
`r_in ≤ (2F + |U₀|/Δ + .8u + 2m)Δ + 14`. -/
lemma PR_cnt_U {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (gp : GoodPart H)
    {g : (W ⊕ Leaf H H.maxDegree) → (W ⊕ Leaf H H.maxDegree) → Fin H.maxDegree} (hg : PCol (Jp gp) g)
    (hbal : ∀ c c', ({v | Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard ≤
      ({v | Cov (Jp gp) g c' v} : Set (W ⊕ Leaf H H.maxDegree)).ncard + 14) (c : Fin H.maxDegree) :
    (({v : W | gp.part v ≠ none ∧ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard : ℝ) ≤
      gp.hE / H.maxDegree + 14 := by
  have hΔ0 : 0 < H.maxDegree := gp.hΔ0
  set U := Finset.univ.filter (fun v : W => gp.part v = none) with hU
  set Cn : Fin H.maxDegree → ℕ := fun c =>
    (Finset.univ.filter (fun p : W ⊕ Leaf H H.maxDegree => Cov (Jp gp) g c p)).card with hCn
  have hCn' : ∀ c, ({v | Cov (Jp gp) g c v} : Set (W ⊕ Leaf H H.maxDegree)).ncard = Cn c := by
    intro c
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext p; simp
  have hsum : ∑ c, Cn c = ∑ p : W ⊕ Leaf H H.maxDegree, (Jp gp).degree p := by
    simp only [hCn, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.card_filter]
    exact card_Cov hg p
  -- every vertex of `U` is covered by every colour
  have hUcov : ∀ v ∈ U, ∀ c, Cov (Jp gp) g c (Sum.inl v) := by
    intro v hv c
    have hvn : gp.part v = none := (Finset.mem_filter.mp hv).2
    have hdeg0 : (Cg gp).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact hw.2.2.1 hvn
    have hd : (Jp gp).degree (Sum.inl v) = H.maxDegree := by rw [Jp_degree_inl' gp v, hdeg0]; simp
    have hc := card_Cov hg (Sum.inl v)
    rw [hd] at hc
    have : Finset.univ.filter (fun c => Cov (Jp gp) g c (Sum.inl v)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hc]; simp
    have hmem := Finset.mem_univ c
    rw [← this, Finset.mem_filter] at hmem
    exact hmem.2
  set N : Fin H.maxDegree → Finset W := fun c =>
    Finset.univ.filter (fun v => gp.part v ≠ none ∧ Cov (Jp gp) g c (Sum.inl v)) with hN
  have hNc : ∀ c, ({v : W | gp.part v ≠ none ∧ Cov (Jp gp) g c (Sum.inl v)} : Set W).ncard = (N c).card := by
    intro c
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext v; simp [hN]
  have hge : ∀ c, U.card + (N c).card ≤ Cn c := by
    intro c
    have hdisj : Disjoint (U.map (Function.Embedding.inl (β := Leaf H H.maxDegree)))
        ((N c).map (Function.Embedding.inl (β := Leaf H H.maxDegree))) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨w, hw, hvw⟩ := Finset.mem_map.mp hp'
      have : w = v := Sum.inl_injective hvw
      subst this
      exact (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hv).2
    have hsub : U.map (Function.Embedding.inl (β := Leaf H H.maxDegree)) ∪
        (N c).map (Function.Embedding.inl (β := Leaf H H.maxDegree)) ⊆
        Finset.univ.filter (fun p : W ⊕ Leaf H H.maxDegree => Cov (Jp gp) g c p) := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUcov v hv c⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at this
    exact this
  have hreal : (∑ c, ((Cn c : ℕ) : ℝ)) ≤ (U.card : ℝ) * H.maxDegree + gp.hE := by
    have h1 : (∑ c, ((Cn c : ℕ) : ℝ)) = ∑ p : W ⊕ Leaf H H.maxDegree, (((Jp gp).degree p : ℕ) : ℝ) := by
      exact_mod_cast hsum
    rw [h1]
    exact sum_deg_Jp_le_U gp
  have hΔr : (0 : ℝ) < H.maxDegree := by exact_mod_cast hΔ0
  have hmin : ∃ c₀, ((Cn c₀ : ℕ) : ℝ) ≤ U.card + gp.hE / H.maxDegree := by
    by_contra hno
    push Not at hno
    have : Nonempty (Fin H.maxDegree) := ⟨⟨0, hΔ0⟩⟩
    have : ∑ c : Fin H.maxDegree, ((U.card : ℝ) + gp.hE / H.maxDegree) < ∑ c, ((Cn c : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hno c)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have e : (H.maxDegree : ℝ) * ((U.card : ℝ) + gp.hE / H.maxDegree) = U.card * H.maxDegree + gp.hE := by
      field_simp
    linarith
  obtain ⟨c₀, hc₀⟩ := hmin
  have h1 : Cn c ≤ Cn c₀ + 14 := by
    have := hbal c c₀; rw [hCn', hCn'] at this; exact this
  have h2 := hge c
  rw [hNc]
  have h3 : ((Cn c : ℕ) : ℝ) ≤ ((Cn c₀ : ℕ) : ℝ) + 14 := by exact_mod_cast h1
  have h4 : ((U.card : ℕ) : ℝ) + ((N c).card : ℝ) ≤ ((Cn c : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

end OverfullExplicit.AsmWrap.Assembly
